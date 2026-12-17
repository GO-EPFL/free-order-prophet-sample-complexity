import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q39xRead1 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page5120.discount.slice 256 1))
private theorem q39xRead1Ok : q39xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q39xRead2 : Source := ((Grid.page0.discount.slice 192 1).append 1 (Grid.page5632.discount.slice 128 1))
private theorem q39xRead2Ok : q39xRead2.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q39xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 270 1))
private theorem q39xRead3Ok : q39xRead3.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=270) (m:=1) (by decide +kernel)))
private def q39xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.slice 271 1))
private theorem q39xRead4Ok : q39xRead4.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=271) (m:=1) (by decide +kernel)))
private def q39xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.slice 191 1))
private theorem q39xRead5Ok : q39xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=191) (m:=1) (by decide +kernel)))
private def q39xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.slice 192 1))
private theorem q39xRead6Ok : q39xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=192) (m:=1) (by decide +kernel)))
private def q39xRead7 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page4096.discount.slice 498 1))
private theorem q39xRead7Ok : q39xRead7.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified4096.1.slice (i:=498) (m:=1) (by decide +kernel)))
private def q39xRead8 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page4608.discount.slice 370 1))
private theorem q39xRead8Ok : q39xRead8.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=370) (m:=1) (by decide +kernel)))
private def q39xRead9 : Source := ((Grid.aux0.phi.slice 192 1).append 1 (Grid.aux768.phi.slice 14 1))
private theorem q39xRead9Ok : q39xRead9.Valid 2 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.slice (i:=14) (m:=1) (by decide +kernel)))
private def q39xRead10 : Source := ((Grid.aux0.dphi.slice 192 1).append 1 (Grid.aux768.dphi.slice 14 1))
private theorem q39xRead10Ok : q39xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=14) (m:=1) (by decide +kernel)))
private def q39xRead11 : Source := ((Grid.aux0.dphi.slice 193 1).append 1 (Grid.aux768.dphi.slice 15 1))
private theorem q39xRead11Ok : q39xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=15) (m:=1) (by decide +kernel)))
private def q39xRead12 : Source := ((Grid.aux0.sinc.slice 192 1).append 1 (Grid.aux768.sinc.slice 14 1))
private theorem q39xRead12Ok : q39xRead12.Valid 2 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=14) (m:=1) (by decide +kernel)))
private def q39xRead13 : Source := ((Grid.aux0.sinc.slice 193 1).append 1 (Grid.aux768.sinc.slice 15 1))
private theorem q39xRead13Ok : q39xRead13.Valid 2 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=15) (m:=1) (by decide +kernel)))
private def q39xRead14 : Source := ((Grid.aux0.th.slice 192 1).append 1 (Grid.aux768.th.slice 14 1))
private theorem q39xRead14Ok : q39xRead14.Valid 2 Sample.th :=
  ((Grid.certified0.th.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.certified768.th.slice (i:=14) (m:=1) (by decide +kernel)))
private def q39xRead15 : Source := ((Grid.aux0.th.slice 193 1).append 1 (Grid.aux768.th.slice 15 1))
private theorem q39xRead15Ok : q39xRead15.Valid 2 Sample.th :=
  ((Grid.certified0.th.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.certified768.th.slice (i:=15) (m:=1) (by decide +kernel)))
def q39xInput : Cubes := ⟨⟨⟨0x040001500000000000000000000000000400000000000000,true⟩,⟨0x040001680000000000000000000000000400000c00000000,true⟩⟩,⟨⟨0x04000063d70a3d70000000000000000004000063d70a3d70,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005372d5555400000000000000000400002000000000,true⟩,⟨0x0400006225aaaaaa00000000000000000400002800000001,true⟩⟩,⟨⟨0x040000935c0c4ce7000000000000000004000004a352bdca,true⟩,⟨0x040000b17382f2a900000000000000000400000700361c12,true⟩⟩⟩
def q39xContract : ContractData := ⟨⟨q39xRead1,q39xRead2⟩,⟨⟨0x04000030e000000000000000000000000400000000000000,true⟩,⟨q39xRead3,q39xRead4⟩⟩,⟨⟨0x0400004bf000000000000000000000000400000000000000,true⟩,⟨q39xRead5,q39xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040002906906906e0000000000000000040002906906906e⟩,⟨q39xRead7,q39xRead8⟩,⟨⟨q39xRead9,⟨q39xRead10,q39xRead11⟩⟩,⟨q39xRead9,⟨q39xRead10,q39xRead11⟩⟩⟩,⟨q39xRead12,q39xRead13⟩,⟨q39xRead14,q39xRead15⟩,⟨⟨0x04000118b1f2431f00000000000000000400010000000000,0x0400011e648258b000000000000000000400010000000000⟩,⟨0x040000dc4c58da4b00000000000000000400010aaaaaaaa8,0x040001153b7f0d3400000000000000000400014834834837⟩,⟨0x0400029bbb6fafa6000000000000000004000851eb851e6d,0x04000283a090fbdb00000000000000000400080000000000⟩,⟨0x040000d37a71bf7c00000000000000000400000000000000,true⟩,⟨0x04000071fda1222d00000000000000000400003ffe8014c2,true⟩⟩⟩
theorem q39xContractValid : q39xContract.Valid 2 := ⟨⟨q39xRead1Ok,q39xRead2Ok⟩,⟨q39xRead3Ok,q39xRead4Ok⟩,⟨q39xRead5Ok,q39xRead6Ok⟩,⟨q39xRead7Ok,q39xRead8Ok⟩,⟨⟨q39xRead9Ok,⟨q39xRead10Ok,q39xRead11Ok⟩⟩,⟨q39xRead9Ok,⟨q39xRead10Ok,q39xRead11Ok⟩⟩⟩,⟨q39xRead12Ok,q39xRead13Ok⟩,⟨q39xRead14Ok,q39xRead15Ok⟩⟩
theorem q39xCheck : q39xContract.empty 2 .small q39xInput = true := by decide +kernel
theorem q39xDone  : Solved p12 .small 76 2 q39xInput := q39xContractValid.empty q39xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
