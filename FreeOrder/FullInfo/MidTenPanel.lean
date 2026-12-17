import FreeOrder.Certificate.PanelData
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large

namespace FreeOrder.FullInfo

def pMidTen : Panel :=
⟨140,200,1437002416128,359679532544,-357419704320,-221781350400,181032714240,1352875253760,-1569724956672,159732563968,0,462684160,2525069312,1064648704,
(.arm .x (.arm .y (.arm .h (.arm .l (.num (-18455291392)) (.num (-27242106880))) (.arm .h (.num (-184854315008)) (.num (153646366720)))) (.arm .y (.arm .h (.arm .l (.num (-216957933568)) (.num (-612316733440))) (.num (51995295744))) (.num (871104512)))) (.arm .y (.arm .l (.num (-292725567488)) (.num (-652574081024))) (.num (-16404766720)))),
(.arm .x (.arm .y (.num (188855702528)) (.arm .y (.num (-65352708096)) (.num (-112194285568)))) (.arm .y (.num (-501422209024)) (.arm .y (.num (644447166464)) (.num (-203662811136)))))⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem midTen_valid : pMidTen.valid = true := by decide +kernel
theorem midTen_xy : xy pMidTen.a = true := by decide +kernel

end FreeOrder.FullInfo
