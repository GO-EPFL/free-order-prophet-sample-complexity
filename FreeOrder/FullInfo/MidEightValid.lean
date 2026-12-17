import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem midEight_valid : pMidEight.valid = true := by decide +kernel
theorem midEight_xy : xy pMidEight.a = true := by decide +kernel

end FreeOrder.FullInfo
