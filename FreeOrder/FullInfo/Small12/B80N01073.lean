import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q149xRead1 : Source := (Grid.page5120.discount.slice 256 1)
private theorem q149xRead1Ok : q149xRead1.Valid 1 Sample.v :=
  (Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q149xRead2 : Source := (Grid.page6144.discount.slice 0 1)
private theorem q149xRead2Ok : q149xRead2.Valid 1 Sample.v :=
  (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q149xRead3 : Source := (Grid.page512.discount.slice 16 1)
private theorem q149xRead3Ok : q149xRead3.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=16) (m:=1) (by decide +kernel))
private def q149xRead4 : Source := (Grid.page512.discount.slice 17 1)
private theorem q149xRead4Ok : q149xRead4.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=17) (m:=1) (by decide +kernel))
private def q149xRead5 : Source := (Grid.page1024.discount.slice 191 1)
private theorem q149xRead5Ok : q149xRead5.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=191) (m:=1) (by decide +kernel))
private def q149xRead6 : Source := (Grid.page1024.discount.slice 192 1)
private theorem q149xRead6Ok : q149xRead6.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=192) (m:=1) (by decide +kernel))
private def q149xRead7 : Source := (Grid.page4608.discount.slice 14 1)
private theorem q149xRead7Ok : q149xRead7.Valid 1 Sample.v :=
  (Grid.verified4608.1.slice (i:=14) (m:=1) (by decide +kernel))
private def q149xRead8 : Source := (Grid.page5120.discount.slice 496 1)
private theorem q149xRead8Ok : q149xRead8.Valid 1 Sample.v :=
  (Grid.verified5120.1.slice (i:=496) (m:=1) (by decide +kernel))
private def q149xRead9 : Source := (Grid.aux512.phi.slice 16 1)
private theorem q149xRead9Ok : q149xRead9.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=16) (m:=1) (by decide +kernel))
private def q149xRead10 : Source := (Grid.aux512.dphi.slice 16 1)
private theorem q149xRead10Ok : q149xRead10.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=16) (m:=1) (by decide +kernel))
private def q149xRead11 : Source := (Grid.aux512.dphi.slice 17 1)
private theorem q149xRead11Ok : q149xRead11.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=17) (m:=1) (by decide +kernel))
private def q149xRead12 : Source := (Grid.aux512.phi.slice 241 1)
private theorem q149xRead12Ok : q149xRead12.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=241) (m:=1) (by decide +kernel))
private def q149xRead13 : Source := (Grid.aux512.dphi.slice 241 1)
private theorem q149xRead13Ok : q149xRead13.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=241) (m:=1) (by decide +kernel))
private def q149xRead14 : Source := (Grid.aux512.dphi.slice 242 1)
private theorem q149xRead14Ok : q149xRead14.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=242) (m:=1) (by decide +kernel))
private def q149xRead15 : Source := (Grid.aux512.sinc.slice 16 1)
private theorem q149xRead15Ok : q149xRead15.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=16) (m:=1) (by decide +kernel))
private def q149xRead16 : Source := (Grid.aux512.sinc.slice 242 1)
private theorem q149xRead16Ok : q149xRead16.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=242) (m:=1) (by decide +kernel))
private def q149xRead17 : Source := (Grid.aux512.th.slice 16 1)
private theorem q149xRead17Ok : q149xRead17.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=16) (m:=1) (by decide +kernel))
private def q149xRead18 : Source := (Grid.aux512.th.slice 242 1)
private theorem q149xRead18Ok : q149xRead18.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=242) (m:=1) (by decide +kernel))
def q149xInput : Cubes := ⟨⟨⟨0x0400015000000000,true⟩,⟨0x0400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x04000039aeaaaaaa,true⟩,⟨0x0400006225aaaaaa,true⟩⟩,⟨⟨0x0400004f50f5dd18,true⟩,⟨0x040000618076e8f9,true⟩⟩⟩
def q149xContract : ContractData := ⟨⟨q149xRead1,q149xRead2⟩,⟨⟨0x0400002100000000,true⟩,⟨q149xRead3,q149xRead4⟩⟩,⟨⟨0x0400004bf0000000,true⟩,⟨q149xRead5,q149xRead6⟩⟩,⟨0x0400021555555553,0x040003555555555f⟩,⟨q149xRead7,q149xRead8⟩,⟨⟨q149xRead9,⟨q149xRead10,q149xRead11⟩⟩,⟨q149xRead12,⟨q149xRead13,q149xRead14⟩⟩⟩,⟨q149xRead15,q149xRead16⟩,⟨q149xRead17,q149xRead18⟩,⟨⟨0x04000111a138040d,0x0400011ded8b8c44⟩,⟨0x040000d5dcf4d2d8,0x0400016933b64483⟩,⟨0x0400029bbb6fafa6,0x040003b9403b9412⟩,⟨0x040000e25bd6bb7b,true⟩,⟨0x0400007001aceb98,true⟩⟩⟩
theorem q149xContractValid : q149xContract.Valid 1 := ⟨⟨q149xRead1Ok,q149xRead2Ok⟩,⟨q149xRead3Ok,q149xRead4Ok⟩,⟨q149xRead5Ok,q149xRead6Ok⟩,⟨q149xRead7Ok,q149xRead8Ok⟩,⟨⟨q149xRead9Ok,⟨q149xRead10Ok,q149xRead11Ok⟩⟩,⟨q149xRead12Ok,⟨q149xRead13Ok,q149xRead14Ok⟩⟩⟩,⟨q149xRead15Ok,q149xRead16Ok⟩,⟨q149xRead17Ok,q149xRead18Ok⟩⟩
theorem q149xCheck : q149xContract.empty 1 .small q149xInput = true := by decide +kernel
theorem q149xDone  : Solved p12 .small 80 1 q149xInput := q149xContractValid.empty q149xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
