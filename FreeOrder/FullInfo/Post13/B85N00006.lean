import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q572xRead1 : Source := (Grid.page3072.discount.slice 0 1)
private theorem q572xRead1Ok : q572xRead1.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q572xRead2 : Source := (Grid.page6144.discount.slice 0 1)
private theorem q572xRead2Ok : q572xRead2.Valid 1 Sample.v :=
  (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q572xRead3 : Source := (Grid.page512.discount.slice 96 1)
private theorem q572xRead3Ok : q572xRead3.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=96) (m:=1) (by decide +kernel))
private def q572xRead4 : Source := (Grid.page512.discount.slice 97 1)
private theorem q572xRead4Ok : q572xRead4.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=97) (m:=1) (by decide +kernel))
private def q572xRead5 : Source := (Grid.page0.discount.slice 119 1)
private theorem q572xRead5Ok : q572xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=119) (m:=1) (by decide +kernel))
private def q572xRead6 : Source := (Grid.page0.discount.slice 120 1)
private theorem q572xRead6Ok : q572xRead6.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=120) (m:=1) (by decide +kernel))
private def q572xRead7 : Source := (Grid.page0.discount.slice 0 1)
private theorem q572xRead7Ok : q572xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q572xRead8 : Source := (Grid.page4096.discount.slice 81 1)
private theorem q572xRead8Ok : q572xRead8.Valid 1 Sample.v :=
  (Grid.verified4096.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q572xRead9 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q572xRead9Ok : q572xRead9.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q572xRead10 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q572xRead10Ok : q572xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q572xRead11 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q572xRead11Ok : q572xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q572xRead12 : Source := (Grid.aux5888.phi.slice 137 1)
private theorem q572xRead12Ok : q572xRead12.Valid 1 Sample.phi :=
  (Grid.certified5888.phi.slice (i:=137) (m:=1) (by decide +kernel))
private def q572xRead13 : Source := (Grid.aux5888.dphi.slice 137 1)
private theorem q572xRead13Ok : q572xRead13.Valid 1 Sample.dphi :=
  (Grid.certified5888.dphi.slice (i:=137) (m:=1) (by decide +kernel))
private def q572xRead14 : Source := (Grid.aux5888.dphi.slice 138 1)
private theorem q572xRead14Ok : q572xRead14.Valid 1 Sample.dphi :=
  (Grid.certified5888.dphi.slice (i:=138) (m:=1) (by decide +kernel))
private def q572xRead15 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q572xRead15Ok : q572xRead15.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q572xRead16 : Source := (Grid.aux5888.sinc.slice 138 1)
private theorem q572xRead16Ok : q572xRead16.Valid 1 Sample.sinc :=
  (Grid.certified5888.sinc.slice (i:=138) (m:=1) (by decide +kernel))
private def q572xRead17 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q572xRead17Ok : q572xRead17.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q572xRead18 : Source := (Grid.aux5888.th.slice 138 1)
private theorem q572xRead18Ok : q572xRead18.Valid 1 Sample.th :=
  (Grid.certified5888.th.slice (i:=138) (m:=1) (by decide +kernel))
def q572xInput : Cubes := ⟨⟨⟨0x040000c000000000,true⟩,⟨0x0400018000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400032000000004,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000103dca33175,true⟩⟩⟩
def q572xContract : ContractData := ⟨⟨q572xRead1,q572xRead2⟩,⟨⟨0x0400002600000000,true⟩,⟨q572xRead3,q572xRead4⟩⟩,⟨⟨0x0400000770000000,true⟩,⟨q572xRead5,q572xRead6⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q572xRead7,q572xRead8⟩,⟨⟨q572xRead9,⟨q572xRead10,q572xRead11⟩⟩,⟨q572xRead12,⟨q572xRead13,q572xRead14⟩⟩⟩,⟨q572xRead15,q572xRead16⟩,⟨q572xRead17,q572xRead18⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x04000187fc427f0d⟩,⟨0x0400005389bab1be,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x04000139e5ffb5b4,true⟩⟩⟩
theorem q572xContractValid : q572xContract.Valid 1 := ⟨⟨q572xRead1Ok,q572xRead2Ok⟩,⟨q572xRead3Ok,q572xRead4Ok⟩,⟨q572xRead5Ok,q572xRead6Ok⟩,⟨q572xRead7Ok,q572xRead8Ok⟩,⟨⟨q572xRead9Ok,⟨q572xRead10Ok,q572xRead11Ok⟩⟩,⟨q572xRead12Ok,⟨q572xRead13Ok,q572xRead14Ok⟩⟩⟩,⟨q572xRead15Ok,q572xRead16Ok⟩,⟨q572xRead17Ok,q572xRead18Ok⟩⟩
def q572xLeft : Cubes := ⟨⟨⟨0x040000c000000000,true⟩,⟨0x0400012000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003108155555a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000100c6f0d9a6,true⟩⟩⟩
def q572xRight : Cubes := ⟨⟨⟨0x0400012000000000,true⟩,⟨0x0400018000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003108155555a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000100c6f0d9a6,true⟩⟩⟩
theorem q572xCheck : q572xContract.branchTo 1 .post q572xInput .r ⟨0x040000ac76454e41,true⟩ ⟨0x0400008000000002,true⟩ q572xLeft q572xRight = true := by decide +kernel
theorem q572xDone (hl : Solved p13 .post 84 1 q572xLeft) (hr : Solved p13 .post 84 1 q572xRight) : Solved p13 .post 85 1 q572xInput := q572xContractValid.branchTo q572xCheck hl hr
end FreeOrder.FullInfo.Packed.GenPost13
