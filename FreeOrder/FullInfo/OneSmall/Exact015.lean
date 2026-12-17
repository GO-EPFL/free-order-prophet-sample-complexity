import FreeOrder.FullInfo.BatchLinks
import FreeOrder.FullInfo.OneSmall.Exact006
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.FullInfo.ExactPayment
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q77xInput : Cubes := tailSetInput.drop 36
theorem q77xDone : Solved pMiddleOne .small 84 1 q77xInput :=
  (tailSetDone.slice (a:=36) (m:=1) (by decide +kernel)).of_first
def q78xInput : Cubes := tailSetInput.drop 37
theorem q78xDone : Solved pMiddleOne .small 81 1 q78xInput :=
  (tailSetDone.slice (a:=37) (m:=1) (by decide +kernel)).of_first
def q79xInput : Cubes := tailSetInput.drop 38
theorem q79xDone : Solved pMiddleOne .small 81 1 q79xInput :=
  (tailSetDone.slice (a:=38) (m:=1) (by decide +kernel)).of_first
def q80xInput : Cubes := tailSetInput.drop 39
theorem q80xDone : Solved pMiddleOne .small 81 1 q80xInput :=
  (tailSetDone.slice (a:=39) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
