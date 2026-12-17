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
def q45xInput : Cubes := tailSetInput.drop 4
theorem q45xDone : Solved pMiddleOne .small 81 1 q45xInput :=
  (tailSetDone.slice (a:=4) (m:=1) (by decide +kernel)).of_first
def q46xInput : Cubes := tailSetInput.drop 5
theorem q46xDone : Solved pMiddleOne .small 82 1 q46xInput :=
  (tailSetDone.slice (a:=5) (m:=1) (by decide +kernel)).of_first
def q47xInput : Cubes := tailSetInput.drop 6
theorem q47xDone : Solved pMiddleOne .small 84 1 q47xInput :=
  (tailSetDone.slice (a:=6) (m:=1) (by decide +kernel)).of_first
def q48xInput : Cubes := tailSetInput.drop 7
theorem q48xDone : Solved pMiddleOne .small 81 1 q48xInput :=
  (tailSetDone.slice (a:=7) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
