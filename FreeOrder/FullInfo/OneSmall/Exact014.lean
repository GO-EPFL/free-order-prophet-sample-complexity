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
def q73xInput : Cubes := tailSetInput.drop 32
theorem q73xDone : Solved pMiddleOne .small 81 1 q73xInput :=
  (tailSetDone.slice (a:=32) (m:=1) (by decide +kernel)).of_first
def q74xInput : Cubes := tailSetInput.drop 33
theorem q74xDone : Solved pMiddleOne .small 81 1 q74xInput :=
  (tailSetDone.slice (a:=33) (m:=1) (by decide +kernel)).of_first
def q75xInput : Cubes := tailSetInput.drop 34
theorem q75xDone : Solved pMiddleOne .small 81 1 q75xInput :=
  (tailSetDone.slice (a:=34) (m:=1) (by decide +kernel)).of_first
def q76xInput : Cubes := tailSetInput.drop 35
theorem q76xDone : Solved pMiddleOne .small 82 1 q76xInput :=
  (tailSetDone.slice (a:=35) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
