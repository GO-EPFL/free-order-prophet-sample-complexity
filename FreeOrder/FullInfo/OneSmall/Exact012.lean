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
def q65xInput : Cubes := tailSetInput.drop 24
theorem q65xDone : Solved pMiddleOne .small 84 1 q65xInput :=
  (tailSetDone.slice (a:=24) (m:=1) (by decide +kernel)).of_first
def q66xInput : Cubes := tailSetInput.drop 25
theorem q66xDone : Solved pMiddleOne .small 81 1 q66xInput :=
  (tailSetDone.slice (a:=25) (m:=1) (by decide +kernel)).of_first
def q67xInput : Cubes := tailSetInput.drop 26
theorem q67xDone : Solved pMiddleOne .small 81 1 q67xInput :=
  (tailSetDone.slice (a:=26) (m:=1) (by decide +kernel)).of_first
def q68xInput : Cubes := tailSetInput.drop 27
theorem q68xDone : Solved pMiddleOne .small 81 1 q68xInput :=
  (tailSetDone.slice (a:=27) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
