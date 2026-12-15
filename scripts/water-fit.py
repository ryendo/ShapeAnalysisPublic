#!/usr/bin/env python3
"""Regenerate one ten-point energy stencil and its exact rational minimizer.

Pass --input for a JSON lines cache from this program. Otherwise the code
runs PySCF and saves a new cache at --output. Running the Lean proofs needs
neither PySCF nor this script. A last digit may vary between BLAS builds.
"""
import argparse
import json
import math
import os
from fractions import Fraction
from pathlib import Path

GRIDS = {
    # mean OH length, angle, length step, angle step, diffuse functions
    "plain": (0.9584316, 103.68405, 0.0003, 0.06, False),
    "augmented": (0.958, 104, 0.001, 0.25, True),
    "refined": (0.960548, 104.2886, 0.0004, 0.08, True),
}
SOURCE = Path(__file__).resolve().parents[1] / "ShapeAnalysis/Schrodinger/WaterData.lean"


def geometries(grid):
    r, t, a, b, _ = grid
    for x, y, z in [(0, 0, 0), (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
                    (1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (0, 0, 1)]:
        yield tuple(round(v, 9) for v in (r + a*x, t + b*y, a*z))


def basis_names(diffuse):
    prefix = "aug-" if diffuse else ""
    return prefix + "cc-pcvtz", prefix + "cc-pvtz"


def compute(geometry, diffuse):
    import pyscf
    from pyscf import gto, scf, cc, lib
    lib.num_threads(1)
    oxygen, hydrogen = basis_names(diffuse)
    basis_o = gto.basis.load("cc-pcvtz", "O")
    if diffuse:
        valence = gto.basis.load("cc-pvtz", "O")
        aug = gto.basis.load("aug-cc-pvtz", "O")
        if not all(x in basis_o and x in aug for x in valence):
            raise ValueError("unexpected O basis decomposition")
        basis_o += [x for x in aug if x not in valence]
    r, t, d = geometry
    a = math.radians(t)
    atoms = [("O", (0., 0., 0.)), ("H", (r+d, 0., 0.)),
             ("H", ((r-d)*math.cos(a), (r-d)*math.sin(a), 0.))]
    mol = gto.M(atom=atoms, basis={"O": basis_o, "H": hydrogen}, unit="Angstrom",
                spin=0, charge=0, symmetry=False, max_memory=980, verbose=0)
    if mol.nelectron != 10 or mol.nao != (105 if diffuse else 71):
        raise ValueError("unexpected electron or orbital count")
    hf = scf.RHF(mol)
    hf.conv_tol, hf.conv_tol_grad, hf.max_cycle = 1e-13, 2e-9, 100
    hf.kernel()
    if not hf.converged:
        raise RuntimeError("RHF failed to converge")
    c = cc.CCSD(hf, frozen=0)
    c.conv_tol, c.conv_tol_normt, c.max_cycle = 1e-11, 1e-9, 100
    c.kernel()
    if not c.converged:
        raise RuntimeError("CCSD failed to converge")
    triples = float(c.ccsd_t())
    return dict(geometry=geometry, O=oxygen, H=hydrogen, version=pyscf.__version__,
                method="CCSD(T)", n=mol.nao, hf=float(hf.e_tot),
                ccsd=float(c.e_tot), triples=triples, total=float(c.e_tot+triples))


def read_energies(path, grid):
    rows = {}
    diffuse = grid[-1]
    for line in path.read_text().splitlines():
        d = json.loads(line)
        if (d["O"], d["H"]) != basis_names(diffuse) or d["method"] != "CCSD(T)":
            raise ValueError("basis or method mismatch")
        if d["n"] != (105 if diffuse else 71) or d["ccsd"] + d["triples"] != d["total"]:
            raise ValueError("inconsistent energy record")
        key = tuple(d["geometry"])
        if key in rows:
            raise ValueError(f"duplicate geometry {key}")
        rows[key] = round(Fraction(str(d["total"])) * 10**12)
    return [rows[k] for k in geometries(grid)]


def declaration(name, grid, data):
    r, t, a, b, _ = grid
    def entries(low, high):
        return ", ".join(map(str, data[low:high]))
    return (f"def {name} : Stencil :=\n  ⟨{r}, {t}, {a}, {b},\n"
            f"   {entries(0, 5)},\n   {entries(5, 10)}⟩")


def estimate(grid, data):
    r, t, a, b = map(lambda x: Fraction(str(x)), grid[:4])
    e, xp, xm, yp, ym, pp, pm, mp, mm, split = map(Fraction, data)
    A, B, C = (xp+xm-2*e)/2, (yp+ym-2*e)/2, (pp-pm-mp+mm)/4
    D, E = (xp-xm)/2, (yp-ym)/2
    det = 4*A*B-C*C
    if min(A, det, split-e) <= 0:
        raise ValueError("nonpositive Hessian")
    x, y = (C*E-2*B*D)/det, (C*D-2*A*E)/det
    return float(r+a*x), float(t+b*y), float(det/(4*A*b*b))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sample", choices=GRIDS)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--input", type=Path)
    mode.add_argument("--output", type=Path)
    p.add_argument("--check", action="store_true", help="require exact Lean input match")
    args = p.parse_args()
    grid = GRIDS[args.sample]
    if args.output:
        for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
            os.environ[k] = "1"
        with args.output.open("x") as out:
            for geometry in geometries(grid):
                print(json.dumps(compute(geometry, grid[-1])), file=out, flush=True)
    data = read_energies(args.input or args.output, grid)
    block = declaration(args.sample, grid, data)
    print(block)
    print("OH (angstrom), HOH (degree), angular cost (pEh/degree²)", *estimate(grid, data))
    if args.check and block not in SOURCE.read_text():
        raise SystemExit("input differs from WaterData.lean")


if __name__ == "__main__":
    main()
