import FreeOrder.Certificate.PanelData
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large

namespace FreeOrder.FullInfo

def pMidNine : Panel :=
⟨106,140,1158826745856,293936859648,-85932029952,-153377064960,-242336317440,457097994240,-848527589376,919366696960,0,919683072,1287028736,2197913600,
(.arm .x (.arm .y (.arm .h (.arm .l (.num (-85479886112)) (.arm .l (.num (-209980500992)) (.num (-109206908928)))) (.arm .h (.arm .l (.num (-113459876608)) (.num (17030144000))) (.arm .h (.num (-168426002432)) (.num (569207668736))))) (.arm .y (.arm .h (.arm .l (.num (-470739203968)) (.arm .l (.num (-224176003072)) (.num (-148098875392)))) (.arm .h (.arm .l (.num (322474219520)) (.num (357159518208))) (.num (701612072960)))) (.arm .y (.arm .h (.arm .l (.num (-452219310080)) (.num (213526683648))) (.num (576025985024))) (.num (35298287616))))) (.arm .x (.arm .y (.arm .h (.arm .l (.num (-504869658752)) (.arm .l (.num (-68290785280)) (.num (-142872027136)))) (.arm .h (.num (310503335936)) (.num (502185287680)))) (.arm .y (.arm .h (.arm .l (.num (-33500507136)) (.num (-56253227008))) (.num (122480041984))) (.num (195053920256)))) (.arm .x (.arm .y (.arm .h (.arm .l (.num (661017166848)) (.num (163062439936))) (.num (-755306782720))) (.num (-44827656192))) (.num (434463367168))))),
(.arm .x (.arm .y (.num (265467984896)) (.arm .y (.num (190301526016)) (.num (-212380893184)))) (.arm .x (.arm .y (.num (-296670967808)) (.arm .y (.num (89874030592)) (.num (-272286867456)))) (.arm .y (.num (157361782784)) (.arm .y (.num (258895765504)) (.num (44416614400))))))⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem midNine_valid : pMidNine.valid = true := by decide +kernel
theorem midNine_xy : xy pMidNine.a = true := by decide +kernel

end FreeOrder.FullInfo
