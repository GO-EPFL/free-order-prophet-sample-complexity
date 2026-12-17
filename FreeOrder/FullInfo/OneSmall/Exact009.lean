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
def q53xInput : Cubes := tailSetInput.drop 12
theorem q53xDone : Solved pMiddleOne .small 84 1 q53xInput :=
  (tailSetDone.slice (a:=12) (m:=1) (by decide +kernel)).of_first
def q54xInput : Cubes := tailSetInput.drop 13
theorem q54xDone : Solved pMiddleOne .small 81 1 q54xInput :=
  (tailSetDone.slice (a:=13) (m:=1) (by decide +kernel)).of_first
def q55xInput : Cubes := tailSetInput.drop 14
theorem q55xDone : Solved pMiddleOne .small 81 1 q55xInput :=
  (tailSetDone.slice (a:=14) (m:=1) (by decide +kernel)).of_first
def q56xInput : Cubes := tailSetInput.drop 15
theorem q56xDone : Solved pMiddleOne .small 81 1 q56xInput :=
  (tailSetDone.slice (a:=15) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
