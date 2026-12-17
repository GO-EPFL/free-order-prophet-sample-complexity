import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.Certificate.PanelBridge

open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem midFive_valid : pMidFive.valid = true := by decide +kernel
theorem midFive_xy : xy pMidFive.a = true := by decide +kernel

end FreeOrder.FullInfo
