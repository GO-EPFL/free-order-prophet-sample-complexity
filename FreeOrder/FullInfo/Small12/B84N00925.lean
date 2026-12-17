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
private def q223xRead1 : Source := (Grid.page3072.discount.slice 0 1)
private theorem q223xRead1Ok : q223xRead1.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q223xRead2 : Source := (Grid.page6144.discount.slice 0 1)
private theorem q223xRead2Ok : q223xRead2.Valid 1 Sample.v :=
  (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q223xRead3 : Source := (Grid.page0.discount.slice 163 1)
private theorem q223xRead3Ok : q223xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=163) (m:=1) (by decide +kernel))
private def q223xRead4 : Source := (Grid.page0.discount.slice 164 1)
private theorem q223xRead4Ok : q223xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=164) (m:=1) (by decide +kernel))
private def q223xRead5 : Source := (Grid.page512.discount.slice 209 1)
private theorem q223xRead5Ok : q223xRead5.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=209) (m:=1) (by decide +kernel))
private def q223xRead6 : Source := (Grid.page512.discount.slice 210 1)
private theorem q223xRead6Ok : q223xRead6.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=210) (m:=1) (by decide +kernel))
private def q223xRead7 : Source := (Grid.page1536.discount.slice 471 1)
private theorem q223xRead7Ok : q223xRead7.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=471) (m:=1) (by decide +kernel))
private def q223xRead8 : Source := (Grid.page5632.discount.slice 349 1)
private theorem q223xRead8Ok : q223xRead8.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=349) (m:=1) (by decide +kernel))
private def q223xRead9 : Source := (Grid.aux0.phi.slice 163 1)
private theorem q223xRead9Ok : q223xRead9.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=163) (m:=1) (by decide +kernel))
private def q223xRead10 : Source := (Grid.aux0.dphi.slice 163 1)
private theorem q223xRead10Ok : q223xRead10.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=163) (m:=1) (by decide +kernel))
private def q223xRead11 : Source := (Grid.aux0.dphi.slice 164 1)
private theorem q223xRead11Ok : q223xRead11.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=164) (m:=1) (by decide +kernel))
private def q223xRead12 : Source := (Grid.aux1024.phi.slice 40 1)
private theorem q223xRead12Ok : q223xRead12.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=40) (m:=1) (by decide +kernel))
private def q223xRead13 : Source := (Grid.aux1024.dphi.slice 40 1)
private theorem q223xRead13Ok : q223xRead13.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=40) (m:=1) (by decide +kernel))
private def q223xRead14 : Source := (Grid.aux1024.dphi.slice 41 1)
private theorem q223xRead14Ok : q223xRead14.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=41) (m:=1) (by decide +kernel))
private def q223xRead15 : Source := (Grid.aux0.sinc.slice 163 1)
private theorem q223xRead15Ok : q223xRead15.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=163) (m:=1) (by decide +kernel))
private def q223xRead16 : Source := (Grid.aux1024.sinc.slice 41 1)
private theorem q223xRead16Ok : q223xRead16.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=41) (m:=1) (by decide +kernel))
private def q223xRead17 : Source := (Grid.aux0.th.slice 163 1)
private theorem q223xRead17Ok : q223xRead17.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=163) (m:=1) (by decide +kernel))
private def q223xRead18 : Source := (Grid.aux1024.th.slice 41 1)
private theorem q223xRead18Ok : q223xRead18.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=41) (m:=1) (by decide +kernel))
def q223xInput : Cubes := ⟨⟨⟨0x040000c000000000,true⟩,⟨0x0400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400001539555555,true⟩,⟨0x0400008a9caaaaaa,true⟩⟩,⟨⟨0x0400000126dc1bd8,true⟩,⟨0x040000c1da11b61a,true⟩⟩⟩
def q223xContract : ContractData := ⟨⟨q223xRead1,q223xRead2⟩,⟨⟨0x0400000a30000000,true⟩,⟨q223xRead3,q223xRead4⟩⟩,⟨⟨0x0400002d10000000,true⟩,⟨q223xRead5,q223xRead6⟩⟩,⟨0x0400021555555553,0x040003555555555f⟩,⟨q223xRead7,q223xRead8⟩,⟨⟨q223xRead9,⟨q223xRead10,q223xRead11⟩⟩,⟨q223xRead12,⟨q223xRead13,q223xRead14⟩⟩⟩,⟨q223xRead15,q223xRead16⟩,⟨q223xRead17,q223xRead18⟩,⟨⟨0x0400010e967af69d,0x04000199c0e5c919⟩,⟨0x0400014abc7ef961,0x040002b488deabff⟩,⟨0x040001d8cd45f49c,0x04000c0fd4c745bc⟩,⟨0x0400000000000000,true⟩,⟨0x04000085310a40e8,true⟩⟩⟩
theorem q223xContractValid : q223xContract.Valid 1 := ⟨⟨q223xRead1Ok,q223xRead2Ok⟩,⟨q223xRead3Ok,q223xRead4Ok⟩,⟨q223xRead5Ok,q223xRead6Ok⟩,⟨q223xRead7Ok,q223xRead8Ok⟩,⟨⟨q223xRead9Ok,⟨q223xRead10Ok,q223xRead11Ok⟩⟩,⟨q223xRead12Ok,⟨q223xRead13Ok,q223xRead14Ok⟩⟩⟩,⟨q223xRead15Ok,q223xRead16Ok⟩,⟨q223xRead17Ok,q223xRead18Ok⟩⟩
def q223xLeft : Cubes := ⟨⟨⟨0x040000c000000000,true⟩,⟨0x0400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400001539555555,true⟩,⟨0x0400008a9caaaaaa,true⟩⟩,⟨⟨0x0400000126dc1bd8,true⟩,⟨0x040000618076e8f9,true⟩⟩⟩
def q223xRight : Cubes := ⟨⟨⟨0x040000c000000000,true⟩,⟨0x0400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400001539555555,true⟩,⟨0x0400008a9caaaaaa,true⟩⟩,⟨⟨0x040000618076e8f9,true⟩,⟨0x040000c1da11b61a,true⟩⟩⟩
theorem q223xCheck : q223xContract.branchTo 1 .small q223xInput .b ⟨0x04000092bc2aaaaa,true⟩ ⟨0x0400002c873b645b,true⟩ q223xLeft q223xRight = true := by decide +kernel
theorem q223xDone (hl : Solved p12 .small 83 1 q223xLeft) (hr : Solved p12 .small 83 1 q223xRight) : Solved p12 .small 84 1 q223xInput := q223xContractValid.branchTo q223xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
