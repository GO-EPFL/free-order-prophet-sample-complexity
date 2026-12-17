import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q262xRead1 : Source := (Grid.page1536.discount.slice 0 1)
private theorem q262xRead1Ok : q262xRead1.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q262xRead2 : Source := (Grid.page2048.discount.slice 256 1)
private theorem q262xRead2Ok : q262xRead2.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q262xRead3 : Source := (Grid.page0.discount.slice 279 1)
private theorem q262xRead3Ok : q262xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=279) (m:=1) (by decide +kernel))
private def q262xRead4 : Source := (Grid.page0.discount.slice 280 1)
private theorem q262xRead4Ok : q262xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=280) (m:=1) (by decide +kernel))
private def q262xRead5 : Source := (Grid.page0.discount.slice 0 1)
private theorem q262xRead5Ok : q262xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q262xRead6 : Source := (Grid.page0.discount.slice 1 1)
private theorem q262xRead6Ok : q262xRead6.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q262xRead7 : Source := (Grid.aux2304.phi.slice 0 1)
private theorem q262xRead7Ok : q262xRead7.Valid 1 Sample.phi :=
  (Grid.certified2304.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q262xRead8 : Source := (Grid.aux2304.dphi.slice 0 1)
private theorem q262xRead8Ok : q262xRead8.Valid 1 Sample.dphi :=
  (Grid.certified2304.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q262xRead9 : Source := (Grid.aux2304.dphi.slice 1 1)
private theorem q262xRead9Ok : q262xRead9.Valid 1 Sample.dphi :=
  (Grid.certified2304.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q262xRead10 : Source := (Grid.aux2304.sinc.slice 0 1)
private theorem q262xRead10Ok : q262xRead10.Valid 1 Sample.sinc :=
  (Grid.certified2304.sinc.slice (i:=0) (m:=1) (by decide +kernel))
private def q262xRead11 : Source := (Grid.aux2304.sinc.slice 1 1)
private theorem q262xRead11Ok : q262xRead11.Valid 1 Sample.sinc :=
  (Grid.certified2304.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q262xRead12 : Source := (Grid.aux2304.th.slice 0 1)
private theorem q262xRead12Ok : q262xRead12.Valid 1 Sample.th :=
  (Grid.certified2304.th.slice (i:=0) (m:=1) (by decide +kernel))
private def q262xRead13 : Source := (Grid.aux2304.th.slice 1 1)
private theorem q262xRead13Ok : q262xRead13.Valid 1 Sample.th :=
  (Grid.certified2304.th.slice (i:=1) (m:=1) (by decide +kernel))
def q262xInput : Cubes := ⟨⟨⟨0x0400006000000000,true⟩,⟨0x0400009000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400014000000002,true⟩⟩,⟨⟨0x0400002cc4395244,true⟩,⟨0x0400004e826c8f5b,true⟩⟩⟩
def q262xContract : ContractData := ⟨⟨q262xRead1,q262xRead2⟩,⟨⟨0x0400001170000000,true⟩,⟨q262xRead3,q262xRead4⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q262xRead5,q262xRead6⟩⟩,⟨0x040001638e38e38d,0x040001aaaaaaaaad⟩,⟨q262xRead5,q262xRead5⟩,⟨⟨q262xRead7,⟨q262xRead8,q262xRead9⟩⟩,⟨q262xRead7,⟨q262xRead8,q262xRead9⟩⟩⟩,⟨q262xRead10,q262xRead11⟩,⟨q262xRead12,q262xRead13⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x040000d555555556⟩,⟨0x040001111111110e,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000b2b0e85530,true⟩⟩⟩
theorem q262xContractValid : q262xContract.Valid 1 := ⟨⟨q262xRead1Ok,q262xRead2Ok⟩,⟨q262xRead3Ok,q262xRead4Ok⟩,⟨q262xRead5Ok,q262xRead6Ok⟩,⟨q262xRead5Ok,q262xRead5Ok⟩,⟨⟨q262xRead7Ok,⟨q262xRead8Ok,q262xRead9Ok⟩⟩,⟨q262xRead7Ok,⟨q262xRead8Ok,q262xRead9Ok⟩⟩⟩,⟨q262xRead10Ok,q262xRead11Ok⟩,⟨q262xRead12Ok,q262xRead13Ok⟩⟩
theorem q262xCheck : Quick.ContractData.empty q262xContract 1 .long q262xInput = true := by decide +kernel
theorem q262xDone  : Solved p13 .long 82 1 q262xInput := Quick.empty q262xContractValid q262xCheck
end FreeOrder.FullInfo.Packed.GenLong13
