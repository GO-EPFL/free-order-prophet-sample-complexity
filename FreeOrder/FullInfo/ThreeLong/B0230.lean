import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile61440
import FreeOrder.FullInfo.HighGrid.Tile66048
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreeLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q230xRead1 : Source := (Grid.page67584.discount.slice 0 1)
private theorem q230xRead1Ok : q230xRead1.Valid 1 Sample.v :=
  (Grid.verified67584.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q230xRead2 : Source := (Grid.page73728.discount.slice 0 1)
private theorem q230xRead2Ok : q230xRead2.Valid 1 Sample.v :=
  (Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q230xRead3 : Source := (Grid.page0.discount.slice 41 1)
private theorem q230xRead3Ok : q230xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=41) (m:=1) (by decide +kernel))
private def q230xRead4 : Source := (Grid.page0.discount.slice 42 1)
private theorem q230xRead4Ok : q230xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=42) (m:=1) (by decide +kernel))
private def q230xRead5 : Source := (Grid.page7168.discount.slice 13 1)
private theorem q230xRead5Ok : q230xRead5.Valid 1 Sample.v :=
  (Grid.verified7168.1.slice (i:=13) (m:=1) (by decide +kernel))
private def q230xRead6 : Source := (Grid.page7168.discount.slice 14 1)
private theorem q230xRead6Ok : q230xRead6.Valid 1 Sample.v :=
  (Grid.verified7168.1.slice (i:=14) (m:=1) (by decide +kernel))
private def q230xRead7 : Source := (Grid.page1024.discount.slice 13 1)
private theorem q230xRead7Ok : q230xRead7.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=13) (m:=1) (by decide +kernel))
private def q230xRead8 : Source := (Grid.page11776.discount.slice 435 1)
private theorem q230xRead8Ok : q230xRead8.Valid 1 Sample.v :=
  (Grid.verified11776.1.slice (i:=435) (m:=1) (by decide +kernel))
private def q230xRead9 : Source := (Grid.aux61440.phi.slice 76 1)
private theorem q230xRead9Ok : q230xRead9.Valid 1 Sample.phi :=
  (Grid.certified61440.phi.slice (i:=76) (m:=1) (by decide +kernel))
private def q230xRead10 : Source := (Grid.aux61440.dphi.slice 76 1)
private theorem q230xRead10Ok : q230xRead10.Valid 1 Sample.dphi :=
  (Grid.certified61440.dphi.slice (i:=76) (m:=1) (by decide +kernel))
private def q230xRead11 : Source := (Grid.aux61440.dphi.slice 77 1)
private theorem q230xRead11Ok : q230xRead11.Valid 1 Sample.dphi :=
  (Grid.certified61440.dphi.slice (i:=77) (m:=1) (by decide +kernel))
private def q230xRead12 : Source := (Grid.aux66304.phi.slice 243 1)
private theorem q230xRead12Ok : q230xRead12.Valid 1 Sample.phi :=
  (Grid.certified66304.phi.slice (i:=243) (m:=1) (by decide +kernel))
private def q230xRead13 : Source := (Grid.aux66304.dphi.slice 243 1)
private theorem q230xRead13Ok : q230xRead13.Valid 1 Sample.dphi :=
  (Grid.certified66304.dphi.slice (i:=243) (m:=1) (by decide +kernel))
private def q230xRead14 : Source := (Grid.aux66304.dphi.slice 244 1)
private theorem q230xRead14Ok : q230xRead14.Valid 1 Sample.dphi :=
  (Grid.certified66304.dphi.slice (i:=244) (m:=1) (by decide +kernel))
private def q230xRead15 : Source := (Grid.aux61440.sinc.slice 76 1)
private theorem q230xRead15Ok : q230xRead15.Valid 1 Sample.sinc :=
  (Grid.certified61440.sinc.slice (i:=76) (m:=1) (by decide +kernel))
private def q230xRead16 : Source := (Grid.aux66304.sinc.slice 244 1)
private theorem q230xRead16Ok : q230xRead16.Valid 1 Sample.sinc :=
  (Grid.certified66304.sinc.slice (i:=244) (m:=1) (by decide +kernel))
private def q230xRead17 : Source := (Grid.aux61440.th.slice 76 1)
private theorem q230xRead17Ok : q230xRead17.Valid 1 Sample.th :=
  (Grid.certified61440.th.slice (i:=76) (m:=1) (by decide +kernel))
private def q230xRead18 : Source := (Grid.aux66304.th.slice 244 1)
private theorem q230xRead18Ok : q230xRead18.Valid 1 Sample.th :=
  (Grid.certified66304.th.slice (i:=244) (m:=1) (by decide +kernel))
def q230xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x040000051eb851eb,true⟩,⟨0x04000007ae147ae2,true⟩⟩,⟨⟨0x0402eef000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q230xContract : ContractData := ⟨⟨q230xRead1,q230xRead2⟩,⟨⟨0x0400000290000000,true⟩,⟨q230xRead3,q230xRead4⟩⟩,⟨⟨0x040001c0d0000000,true⟩,⟨q230xRead5,q230xRead6⟩⟩,⟨0x0400215555555235,0x0400320000000515⟩,⟨q230xRead7,q230xRead8⟩,⟨⟨q230xRead9,⟨q230xRead10,q230xRead11⟩⟩,⟨q230xRead12,⟨q230xRead13,q230xRead14⟩⟩⟩,⟨q230xRead15,q230xRead16⟩,⟨q230xRead17,q230xRead18⟩,⟨⟨0x04000100a9171006,0x040002845673527a⟩,⟨0x040012c3e77ea965,0x04002f9603933ff3⟩,⟨0x0400000050acea3d,0x040000005745b1b9⟩,⟨0x0400000000000000,true⟩,⟨0x0400075ac2a3816c,true⟩⟩⟩
theorem q230xContractValid : q230xContract.Valid 1 := ⟨⟨q230xRead1Ok,q230xRead2Ok⟩,⟨q230xRead3Ok,q230xRead4Ok⟩,⟨q230xRead5Ok,q230xRead6Ok⟩,⟨q230xRead7Ok,q230xRead8Ok⟩,⟨⟨q230xRead9Ok,⟨q230xRead10Ok,q230xRead11Ok⟩⟩,⟨q230xRead12Ok,⟨q230xRead13Ok,q230xRead14Ok⟩⟩⟩,⟨q230xRead15Ok,q230xRead16Ok⟩,⟨q230xRead17Ok,q230xRead18Ok⟩⟩
theorem q230xCheck : Wide.empty q230xContract 1 .long q230xInput = true := by decide +kernel
theorem q230xDone  : Solved pMiddleThree .long 1 1 q230xInput := Wide.empty_correct q230xContractValid q230xCheck
end FreeOrder.FullInfo.Packed.GenThreeLong
