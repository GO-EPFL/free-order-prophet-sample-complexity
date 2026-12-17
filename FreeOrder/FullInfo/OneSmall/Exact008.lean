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
def q49xInput : Cubes := tailSetInput.drop 8
theorem q49xDone : Solved pMiddleOne .small 81 1 q49xInput :=
  (tailSetDone.slice (a:=8) (m:=1) (by decide +kernel)).of_first
def q50xInput : Cubes := tailSetInput.drop 9
theorem q50xDone : Solved pMiddleOne .small 81 1 q50xInput :=
  (tailSetDone.slice (a:=9) (m:=1) (by decide +kernel)).of_first
def q51xInput : Cubes := tailSetInput.drop 10
theorem q51xDone : Solved pMiddleOne .small 81 1 q51xInput :=
  (tailSetDone.slice (a:=10) (m:=1) (by decide +kernel)).of_first
def q52xInput : Cubes := tailSetInput.drop 11
theorem q52xDone : Solved pMiddleOne .small 82 1 q52xInput :=
  (tailSetDone.slice (a:=11) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
