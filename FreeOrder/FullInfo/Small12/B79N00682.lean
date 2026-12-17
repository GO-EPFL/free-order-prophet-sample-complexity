import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q126xRead1 : Source := (Grid.page512.discount.slice 256 1)
private theorem q126xRead1Ok : q126xRead1.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q126xRead2 : Source := (Grid.page1536.discount.slice 0 1)
private theorem q126xRead2Ok : q126xRead2.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q126xRead3 : Source := (Grid.page0.discount.slice 0 1)
private theorem q126xRead3Ok : q126xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q126xRead4 : Source := (Grid.page0.discount.slice 1 1)
private theorem q126xRead4Ok : q126xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q126xRead5 : Source := (Grid.page0.discount.slice 168 1)
private theorem q126xRead5Ok : q126xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=168) (m:=1) (by decide +kernel))
private def q126xRead6 : Source := (Grid.aux1280.phi.slice 87 1)
private theorem q126xRead6Ok : q126xRead6.Valid 1 Sample.phi :=
  (Grid.certified1280.phi.slice (i:=87) (m:=1) (by decide +kernel))
private def q126xRead7 : Source := (Grid.aux1280.dphi.slice 87 1)
private theorem q126xRead7Ok : q126xRead7.Valid 1 Sample.dphi :=
  (Grid.certified1280.dphi.slice (i:=87) (m:=1) (by decide +kernel))
private def q126xRead8 : Source := (Grid.aux1280.dphi.slice 88 1)
private theorem q126xRead8Ok : q126xRead8.Valid 1 Sample.dphi :=
  (Grid.certified1280.dphi.slice (i:=88) (m:=1) (by decide +kernel))
private def q126xRead9 : Source := (Grid.aux1536.phi.slice 0 1)
private theorem q126xRead9Ok : q126xRead9.Valid 1 Sample.phi :=
  (Grid.certified1536.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q126xRead10 : Source := (Grid.aux1536.dphi.slice 0 1)
private theorem q126xRead10Ok : q126xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1536.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q126xRead11 : Source := (Grid.aux1536.dphi.slice 1 1)
private theorem q126xRead11Ok : q126xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1536.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q126xRead12 : Source := (Grid.aux1280.sinc.slice 87 1)
private theorem q126xRead12Ok : q126xRead12.Valid 1 Sample.sinc :=
  (Grid.certified1280.sinc.slice (i:=87) (m:=1) (by decide +kernel))
private def q126xRead13 : Source := (Grid.aux1536.sinc.slice 1 1)
private theorem q126xRead13Ok : q126xRead13.Valid 1 Sample.sinc :=
  (Grid.certified1536.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q126xRead14 : Source := (Grid.aux1280.th.slice 87 1)
private theorem q126xRead14Ok : q126xRead14.Valid 1 Sample.th :=
  (Grid.certified1280.th.slice (i:=87) (m:=1) (by decide +kernel))
private def q126xRead15 : Source := (Grid.aux1536.th.slice 1 1)
private theorem q126xRead15Ok : q126xRead15.Valid 1 Sample.th :=
  (Grid.certified1536.th.slice (i:=1) (m:=1) (by decide +kernel))
def q126xInput : Cubes := ⟨⟨⟨0x0400003000000000,true⟩,⟨0x0400006000000000,true⟩⟩,⟨⟨0x04000063d70a3d70,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x040000db13b13b15,true⟩,⟨0x040000f62762762a,true⟩⟩,⟨⟨0x0400001c6f8bdfa1,true⟩,⟨0x0400002e03acf76f,true⟩⟩⟩
def q126xContract : ContractData := ⟨⟨q126xRead1,q126xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q126xRead3,q126xRead4⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q126xRead3,q126xRead4⟩⟩,⟨0x0400021555555553,0x040002906906906e⟩,⟨q126xRead3,q126xRead5⟩,⟨⟨q126xRead6,⟨q126xRead7,q126xRead8⟩⟩,⟨q126xRead9,⟨q126xRead10,q126xRead11⟩⟩⟩,⟨q126xRead12,q126xRead13⟩,⟨q126xRead14,q126xRead15⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400010aaaaaaaa8,0x0400014ef930fe64⟩,⟨0x0400010a3d70a3d4,0x0400012b2564ac94⟩,⟨0x0400000000000000,true⟩,⟨0x040000b0affe3648,true⟩⟩⟩
theorem q126xContractValid : q126xContract.Valid 1 := ⟨⟨q126xRead1Ok,q126xRead2Ok⟩,⟨q126xRead3Ok,q126xRead4Ok⟩,⟨q126xRead3Ok,q126xRead4Ok⟩,⟨q126xRead3Ok,q126xRead5Ok⟩,⟨⟨q126xRead6Ok,⟨q126xRead7Ok,q126xRead8Ok⟩⟩,⟨q126xRead9Ok,⟨q126xRead10Ok,q126xRead11Ok⟩⟩⟩,⟨q126xRead12Ok,q126xRead13Ok⟩,⟨q126xRead14Ok,q126xRead15Ok⟩⟩
theorem q126xCheck : q126xContract.empty 1 .small q126xInput = true := by decide +kernel
theorem q126xDone  : Solved p12 .small 79 1 q126xInput := q126xContractValid.empty q126xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
