import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q192xRead1 : Source := (Grid.page3072.discount.pull 2 0x0)
private theorem q192xRead1Ok : q192xRead1.Valid 2 Sample.v :=
  (Grid.verified3072.1.pullFull 2 0x0)
private def q192xRead2 : Source := (Grid.page6144.discount.pull 2 0x0)
private theorem q192xRead2Ok : q192xRead2.Valid 2 Sample.v :=
  (Grid.verified6144.1.pullFull 2 0x0)
private def q192xRead3 : Source := (Grid.page0.discount.pull 2 0x146a3)
private theorem q192xRead3Ok : q192xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x146a3)
private def q192xRead4 : Source := (Grid.page0.discount.pull 2 0x148a4)
private theorem q192xRead4Ok : q192xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x148a4)
private def q192xRead5 : Source := (Grid.page512.discount.pull 2 0x1a2d1)
private theorem q192xRead5Ok : q192xRead5.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x1a2d1)
private def q192xRead6 : Source := (Grid.page512.discount.pull 2 0x1a4d2)
private theorem q192xRead6Ok : q192xRead6.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x1a4d2)
private def q192xRead7 : Source := (Grid.page1536.discount.pull 2 0x3afd7)
private theorem q192xRead7Ok : q192xRead7.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x3afd7)
private def q192xRead8 : Source := (Grid.page5632.discount.pull 2 0x2bb5d)
private theorem q192xRead8Ok : q192xRead8.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x2bb5d)
private def q192xRead9 : Source := (Grid.aux0.phi.pull 2 0x146a3)
private theorem q192xRead9Ok : q192xRead9.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x146a3 (by decide +kernel))
private def q192xRead10 : Source := (Grid.aux0.dphi.pull 2 0x146a3)
private theorem q192xRead10Ok : q192xRead10.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x146a3 (by decide +kernel))
private def q192xRead11 : Source := (Grid.aux0.dphi.pull 2 0x148a4)
private theorem q192xRead11Ok : q192xRead11.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x148a4 (by decide +kernel))
private def q192xRead12 : Source := (Grid.aux1024.phi.pull 2 0x5028)
private theorem q192xRead12Ok : q192xRead12.Valid 2 Sample.phi :=
  (Grid.certified1024.phi.short 2 0x5028 (by decide +kernel))
private def q192xRead13 : Source := (Grid.aux1024.dphi.pull 2 0x5028)
private theorem q192xRead13Ok : q192xRead13.Valid 2 Sample.dphi :=
  (Grid.certified1024.dphi.short 2 0x5028 (by decide +kernel))
private def q192xRead14 : Source := (Grid.aux1024.dphi.pull 2 0x5229)
private theorem q192xRead14Ok : q192xRead14.Valid 2 Sample.dphi :=
  (Grid.certified1024.dphi.short 2 0x5229 (by decide +kernel))
private def q192xRead15 : Source := (Grid.aux0.sinc.pull 2 0x146a3)
private theorem q192xRead15Ok : q192xRead15.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x146a3 (by decide +kernel))
private def q192xRead16 : Source := (Grid.aux1024.sinc.pull 2 0x5229)
private theorem q192xRead16Ok : q192xRead16.Valid 2 Sample.sinc :=
  (Grid.certified1024.sinc.short 2 0x5229 (by decide +kernel))
private def q192xRead17 : Source := (Grid.aux0.th.pull 2 0x146a3)
private theorem q192xRead17Ok : q192xRead17.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x146a3 (by decide +kernel))
private def q192xRead18 : Source := (Grid.aux1024.th.pull 2 0x5229)
private theorem q192xRead18Ok : q192xRead18.Valid 2 Sample.th :=
  (Grid.certified1024.th.short 2 0x5229 (by decide +kernel))
def q192xInput : Cubes := ⟨⟨⟨0x040000c0000000000000000000000000040000c000000000,true⟩,⟨0x040001800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000153955555500000000000000000400001539555555,true⟩,⟨0x0400008a9caaaaaa00000000000000000400008a9caaaaaa,true⟩⟩,⟨⟨0x040000618076e8f900000000000000000400000126dc1bd8,true⟩,⟨0x040000c1da11b61a0000000000000000040000618076e8f9,true⟩⟩⟩
def q192xContract : ContractData := ⟨⟨q192xRead1,q192xRead2⟩,⟨⟨0x0400000a3000000000000000000000000400000a30000000,true⟩,⟨q192xRead3,q192xRead4⟩⟩,⟨⟨0x0400002d1000000000000000000000000400002d10000000,true⟩,⟨q192xRead5,q192xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q192xRead7,q192xRead8⟩,⟨⟨q192xRead9,⟨q192xRead10,q192xRead11⟩⟩,⟨q192xRead12,⟨q192xRead13,q192xRead14⟩⟩⟩,⟨q192xRead15,q192xRead16⟩,⟨q192xRead17,q192xRead18⟩,⟨⟨0x0400010e967af69d00000000000000000400010e967af69d,0x04000199c0e5c919000000000000000004000199c0e5c919⟩,⟨0x0400014abc7ef96100000000000000000400014abc7ef961,0x040002b488deabff0000000000000000040002b488deabff⟩,⟨0x040001d8cd45f49c0000000000000000040001d8cd45f49c,0x04000c0fd4c745bc000000000000000004000c0fd4c745bc⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x04000085310a40e8000000000000000004000085310a40e8,true⟩⟩⟩
theorem q192xContractValid : q192xContract.Valid 2 := ⟨⟨q192xRead1Ok,q192xRead2Ok⟩,⟨q192xRead3Ok,q192xRead4Ok⟩,⟨q192xRead5Ok,q192xRead6Ok⟩,⟨q192xRead7Ok,q192xRead8Ok⟩,⟨⟨q192xRead9Ok,⟨q192xRead10Ok,q192xRead11Ok⟩⟩,⟨q192xRead12Ok,⟨q192xRead13Ok,q192xRead14Ok⟩⟩⟩,⟨q192xRead15Ok,q192xRead16Ok⟩,⟨q192xRead17Ok,q192xRead18Ok⟩⟩
def q192xLeft : Cubes := ⟨⟨⟨0x040000c0000000000000000000000000040000c000000000,true⟩,⟨0x040001200000000000000000000000000400012000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000153955555500000000000000000400001539555555,true⟩,⟨0x0400008a9caaaaaa00000000000000000400008a9caaaaaa,true⟩⟩,⟨⟨0x040000618076e8f900000000000000000400000126dc1bd8,true⟩,⟨0x040000c1da11b61a0000000000000000040000618076e8f9,true⟩⟩⟩
def q192xRight : Cubes := ⟨⟨⟨0x040001200000000000000000000000000400012000000000,true⟩,⟨0x040001800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000153955555500000000000000000400001539555555,true⟩,⟨0x0400008a9caaaaaa00000000000000000400008a9caaaaaa,true⟩⟩,⟨⟨0x040000618076e8f900000000000000000400000126dc1bd8,true⟩,⟨0x040000c1da11b61a0000000000000000040000618076e8f9,true⟩⟩⟩
theorem q192xCheck : q192xContract.branchTo 2 .small q192xInput .r ⟨0x04000092bc2aaaaa000000000000000004000092bc2aaaaa,true⟩ ⟨0x0400002c873b645b00000000000000000400002c873b645b,true⟩ q192xLeft q192xRight = true := by decide +kernel
theorem q192xDone (hl : Solved p12 .small 82 2 q192xLeft) (hr : Solved p12 .small 82 2 q192xRight) : Solved p12 .small 83 2 q192xInput := q192xContractValid.branchTo q192xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
