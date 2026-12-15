import TriangleSimplicity.MomentEntries
import TriangleSimplicity.MomentRows

namespace TriangleSimplicity.Moments
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
def paircc : Entries := ⟨23994326099830358166128640,1159905369721520943066562560,1537408769780737409336709120,1098438574550725340550512640⟩
theorem paircc_eq : entries fixedTrial.c fixedTrial.c = paircc := by decide +kernel
def paircd : Entries := ⟨422319714686097617571840,56370025657869019364136960,90578241494631068946001920,53268557160758952851527680⟩
theorem paircd_eq : entries fixedTrial.c fixedTrial.d = paircd := by decide +kernel
def pairdd : Entries := ⟨23108244758138992702533120,1848384158823726842684620800,2772520859923190145917890560,1748187706283765635545538560⟩
theorem pairdd_eq : entries fixedTrial.d fixedTrial.d = pairdd := by decide +kernel

end TriangleSimplicity.Moments
