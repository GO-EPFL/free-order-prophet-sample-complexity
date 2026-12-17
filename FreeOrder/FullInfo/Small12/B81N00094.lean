import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q167xRead1 : Source := ((Grid.page512.discount.slice 256 1).append 1 (Grid.page2048.discount.slice 256 1))
private theorem q167xRead1Ok : q167xRead1.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q167xRead2 : Source := ((Grid.page1536.discount.slice 0 1).append 1 (Grid.page3072.discount.slice 0 1))
private theorem q167xRead2Ok : q167xRead2.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q167xRead3 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q167xRead3Ok : q167xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q167xRead4 : Source := (Grid.page0.discount.pull 2 0x201)
private theorem q167xRead4Ok : q167xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x201)
private def q167xRead5 : Source := (Grid.page0.discount.pull 2 0x37a00)
private theorem q167xRead5Ok : q167xRead5.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x37a00)
private def q167xRead6 : Source := (Grid.page0.discount.pull 2 0x37c01)
private theorem q167xRead6Ok : q167xRead6.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x37c01)
private def q167xRead7 : Source := (Grid.page0.discount.pull 2 0x2a314)
private theorem q167xRead7Ok : q167xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2a314)
private def q167xRead8 : Source := ((Grid.page1536.discount.slice 0 1).append 1 (Grid.page2048.discount.slice 102 1))
private theorem q167xRead8Ok : q167xRead8.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=102) (m:=1) (by decide +kernel)))
private def q167xRead9 : Source := ((Grid.aux0.phi.slice 0 1).append 1 (Grid.aux768.phi.slice 153 1))
private theorem q167xRead9Ok : q167xRead9.Valid 2 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.slice (i:=153) (m:=1) (by decide +kernel)))
private def q167xRead10 : Source := ((Grid.aux0.dphi.slice 0 1).append 1 (Grid.aux768.dphi.slice 153 1))
private theorem q167xRead10Ok : q167xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=153) (m:=1) (by decide +kernel)))
private def q167xRead11 : Source := ((Grid.aux0.dphi.slice 1 1).append 1 (Grid.aux768.dphi.slice 154 1))
private theorem q167xRead11Ok : q167xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=154) (m:=1) (by decide +kernel)))
private def q167xRead12 : Source := ((Grid.aux256.phi.slice 235 1).append 1 (Grid.aux1792.phi.slice 174 1))
private theorem q167xRead12Ok : q167xRead12.Valid 2 Sample.phi :=
  ((Grid.certified256.phi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel)))
private def q167xRead13 : Source := ((Grid.aux256.dphi.slice 235 1).append 1 (Grid.aux1792.dphi.slice 174 1))
private theorem q167xRead13Ok : q167xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel)))
private def q167xRead14 : Source := ((Grid.aux256.dphi.slice 236 1).append 1 (Grid.aux1792.dphi.slice 175 1))
private theorem q167xRead14Ok : q167xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel)))
private def q167xRead15 : Source := ((Grid.aux0.sinc.slice 0 1).append 1 (Grid.aux768.sinc.slice 153 1))
private theorem q167xRead15Ok : q167xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=153) (m:=1) (by decide +kernel)))
private def q167xRead16 : Source := ((Grid.aux256.sinc.slice 236 1).append 1 (Grid.aux1792.sinc.slice 175 1))
private theorem q167xRead16Ok : q167xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified256.sinc.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified1792.sinc.slice (i:=175) (m:=1) (by decide +kernel)))
private def q167xRead17 : Source := ((Grid.aux0.th.slice 0 1).append 1 (Grid.aux768.th.slice 153 1))
private theorem q167xRead17Ok : q167xRead17.Valid 2 Sample.th :=
  ((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified768.th.slice (i:=153) (m:=1) (by decide +kernel)))
private def q167xRead18 : Source := ((Grid.aux256.th.slice 236 1).append 1 (Grid.aux1792.th.slice 175 1))
private theorem q167xRead18Ok : q167xRead18.Valid 2 Sample.th :=
  ((Grid.certified256.th.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified1792.th.slice (i:=175) (m:=1) (by decide +kernel)))
def q167xInput : Cubes := ⟨⟨⟨0x040000900000000000000000000000000400003000000000,true⟩,⟨0x040000c00000000000000000000000000400006000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x0400000eaf3e198a00000000000000000400000000000000,true⟩,⟨0x0400006c558744b80000000000000000040000500dcf57e2,true⟩⟩⟩
def q167xContract : ContractData := ⟨⟨q167xRead1,q167xRead2⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q167xRead3,q167xRead4⟩⟩,⟨⟨0x0400001bd000000000000000000000000400000000000000,true⟩,⟨q167xRead5,q167xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q167xRead7,q167xRead8⟩,⟨⟨q167xRead9,⟨q167xRead10,q167xRead11⟩⟩,⟨q167xRead12,⟨q167xRead13,q167xRead14⟩⟩⟩,⟨q167xRead15,q167xRead16⟩,⟨q167xRead17,q167xRead18⟩,⟨⟨0x04000189cef59ad20000000000000000040001e52f70a05f,0x040006930898a3840000000000000000040007eb2cea5a29⟩,⟨0x04000115a9120cec000000000000000004000113a9cacf8f,0x0400021829c421730000000000000000040001f9bdfe93e4⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001555555555600000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000b4a3b74c9000000000000000000400005a827999fc,true⟩⟩⟩
theorem q167xContractValid : q167xContract.Valid 2 := ⟨⟨q167xRead1Ok,q167xRead2Ok⟩,⟨q167xRead3Ok,q167xRead4Ok⟩,⟨q167xRead5Ok,q167xRead6Ok⟩,⟨q167xRead7Ok,q167xRead8Ok⟩,⟨⟨q167xRead9Ok,⟨q167xRead10Ok,q167xRead11Ok⟩⟩,⟨q167xRead12Ok,⟨q167xRead13Ok,q167xRead14Ok⟩⟩⟩,⟨q167xRead15Ok,q167xRead16Ok⟩,⟨q167xRead17Ok,q167xRead18Ok⟩⟩
def q167xLeft : Cubes := ⟨⟨⟨0x040000900000000000000000000000000400003000000000,true⟩,⟨0x040000c00000000000000000000000000400006000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x0400000eaf3e198a00000000000000000400000000000000,true⟩,⟨0x0400003d8262af2100000000000000000400002806e7abf1,true⟩⟩⟩
def q167xRight : Cubes := ⟨⟨⟨0x040000900000000000000000000000000400003000000000,true⟩,⟨0x040000c00000000000000000000000000400006000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x0400003d8262af2100000000000000000400002806e7abf1,true⟩,⟨0x0400006c558744b80000000000000000040000500dcf57e2,true⟩⟩⟩
theorem q167xCheck : q167xContract.branchTo 2 .small q167xInput .b ⟨0x040000400000000000000000000000000400005000000000,true⟩ ⟨0x0400004e560418960000000000000000040000170a3d70a4,true⟩ q167xLeft q167xRight = true := by decide +kernel
theorem q167xDone (hl : Solved p12 .small 80 2 q167xLeft) (hr : Solved p12 .small 80 2 q167xRight) : Solved p12 .small 81 2 q167xInput := q167xContractValid.branchTo q167xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
