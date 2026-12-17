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
private def q194xRead1 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page1536.discount.slice 0 1)).append 2 ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1536.discount.slice 0 1)))
private theorem q194xRead1Ok : q194xRead1.Valid 4 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q194xRead2 : Source := (((Grid.page1536.discount.slice 0 1).append 1 (Grid.page3072.discount.slice 0 1)).append 2 ((Grid.page1536.discount.slice 0 1).append 1 (Grid.page3072.discount.slice 0 1)))
private theorem q194xRead2Ok : q194xRead2.Valid 4 Sample.v :=
  (((Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q194xRead3 : Source := (Grid.page0.discount.pull 4 0x0)
private theorem q194xRead3Ok : q194xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x0)
private def q194xRead4 : Source := (Grid.page0.discount.pull 4 0x8040201)
private theorem q194xRead4Ok : q194xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x8040201)
private def q194xRead5 : Source := (Grid.page0.discount.pull 4 0x31800c600)
private theorem q194xRead5Ok : q194xRead5.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x31800c600)
private def q194xRead6 : Source := (Grid.page0.discount.pull 4 0x32004c801)
private theorem q194xRead6Ok : q194xRead6.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x32004c801)
private def q194xRead7 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 40 1)).append 2 (Grid.page0.discount.pull 2 0x0))
private theorem q194xRead7Ok : q194xRead7.Valid 4 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=40) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 2 0x0))
private def q194xRead8 : Source := (((Grid.page1536.discount.slice 0 1).append 1 (Grid.page3072.discount.slice 0 1)).append 2 ((Grid.page512.discount.slice 409 1).append 1 (Grid.page2048.discount.slice 409 1)))
private theorem q194xRead8Ok : q194xRead8.Valid 4 Sample.v :=
  (((Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified512.1.slice (i:=409) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=409) (m:=1) (by decide +kernel))))
private def q194xRead9 : Source := ((Grid.aux0.phi.pull 2 0x0).append 2 (Grid.aux512.phi.pull 2 0xcc66))
private theorem q194xRead9Ok : q194xRead9.Valid 4 Sample.phi :=
  ((Grid.certified0.phi.short 2 0x0 (by decide +kernel)).append (Grid.certified512.phi.short 2 0xcc66 (by decide +kernel)))
private def q194xRead10 : Source := ((Grid.aux0.dphi.pull 2 0x0).append 2 (Grid.aux512.dphi.pull 2 0xcc66))
private theorem q194xRead10Ok : q194xRead10.Valid 4 Sample.dphi :=
  ((Grid.certified0.dphi.short 2 0x0 (by decide +kernel)).append (Grid.certified512.dphi.short 2 0xcc66 (by decide +kernel)))
private def q194xRead11 : Source := ((Grid.aux0.dphi.pull 2 0x201).append 2 (Grid.aux512.dphi.pull 2 0xce67))
private theorem q194xRead11Ok : q194xRead11.Valid 4 Sample.dphi :=
  ((Grid.certified0.dphi.short 2 0x201 (by decide +kernel)).append (Grid.certified512.dphi.short 2 0xce67 (by decide +kernel)))
private def q194xRead12 : Source := (((Grid.aux768.phi.pull 2 0x1aed7).append 2 (Grid.aux1536.phi.slice 0 1)).append 3 (Grid.aux1792.phi.slice 174 1))
private theorem q194xRead12Ok : q194xRead12.Valid 4 Sample.phi :=
  (((Grid.certified768.phi.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified1536.phi.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel)))
private def q194xRead13 : Source := (((Grid.aux768.dphi.pull 2 0x1aed7).append 2 (Grid.aux1536.dphi.slice 0 1)).append 3 (Grid.aux1792.dphi.slice 174 1))
private theorem q194xRead13Ok : q194xRead13.Valid 4 Sample.dphi :=
  (((Grid.certified768.dphi.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel)))
private def q194xRead14 : Source := (((Grid.aux768.dphi.pull 2 0x1b0d8).append 2 (Grid.aux1536.dphi.slice 1 1)).append 3 (Grid.aux1792.dphi.slice 175 1))
private theorem q194xRead14Ok : q194xRead14.Valid 4 Sample.dphi :=
  (((Grid.certified768.dphi.short 2 0x1b0d8 (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel)))
private def q194xRead15 : Source := ((Grid.aux0.sinc.pull 2 0x0).append 2 (Grid.aux512.sinc.pull 2 0xcc66))
private theorem q194xRead15Ok : q194xRead15.Valid 4 Sample.sinc :=
  ((Grid.certified0.sinc.short 2 0x0 (by decide +kernel)).append (Grid.certified512.sinc.short 2 0xcc66 (by decide +kernel)))
private def q194xRead16 : Source := (((Grid.aux768.sinc.pull 2 0x1b0d8).append 2 (Grid.aux1536.sinc.slice 1 1)).append 3 (Grid.aux1792.sinc.slice 175 1))
private theorem q194xRead16Ok : q194xRead16.Valid 4 Sample.sinc :=
  (((Grid.certified768.sinc.short 2 0x1b0d8 (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.certified1792.sinc.slice (i:=175) (m:=1) (by decide +kernel)))
private def q194xRead17 : Source := ((Grid.aux0.th.pull 2 0x0).append 2 (Grid.aux512.th.pull 2 0xcc66))
private theorem q194xRead17Ok : q194xRead17.Valid 4 Sample.th :=
  ((Grid.certified0.th.short 2 0x0 (by decide +kernel)).append (Grid.certified512.th.short 2 0xcc66 (by decide +kernel)))
private def q194xRead18 : Source := (((Grid.aux768.th.pull 2 0x1b0d8).append 2 (Grid.aux1536.th.slice 1 1)).append 3 (Grid.aux1792.th.slice 175 1))
private theorem q194xRead18Ok : q194xRead18.Valid 4 Sample.th :=
  (((Grid.certified768.th.short 2 0x1b0d8 (by decide +kernel)).append (Grid.certified1536.th.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.certified1792.th.slice (i:=175) (m:=1) (by decide +kernel)))
def q194xInput : Cubes := ⟨⟨⟨0x0400006000000000000000000000000004000000000000000000000000000000040000600000000000000000000000000400000000000000,true⟩,⟨0x040000c000000000000000000000000004000060000000000000000000000000040000c00000000000000000000000000400006000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400008000000000000000000000000004000080000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040000800000000000000000000000000400008000000000,true⟩⟩,⟨⟨0x040000098a5a019c0000000000000000040000098a5a019c0000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000074cf7f4a85000000000000000004000074cf7f4a8500000000000000000400008712fc59ca00000000000000000400008712fc59ca,true⟩⟩⟩
def q194xContract : ContractData := ⟨⟨q194xRead1,q194xRead2⟩,⟨⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q194xRead3,q194xRead4⟩⟩,⟨⟨0x0400000630000000000000000000000004000000000000000000000000000000040000063000000000000000000000000400000000000000,true⟩,⟨q194xRead5,q194xRead6⟩⟩,⟨0x0400021555555553000000000000000004000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q194xRead7,q194xRead8⟩,⟨⟨q194xRead9,⟨q194xRead10,q194xRead11⟩⟩,⟨q194xRead12,⟨q194xRead13,q194xRead14⟩⟩⟩,⟨q194xRead15,q194xRead16⟩,⟨q194xRead17,q194xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000149870c318900000000000000000400010000000000,0x040001000000000000000000000000000400010000000000000000000000000004000439e6b37d3500000000000000000400010000000000⟩,⟨0x0400010aaaaaaaa800000000000000000400010aaaaaaaa800000000000000000400011ca3ae514300000000000000000400010aaaaaaaa8,0x04000226f5c5e3fb0000000000000000040001da7716a34200000000000000000400024390d9da5c0000000000000000040001f9bdfe93e4⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,0x0400020000000000000000000000000004000200000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000b4d9a39cc60000000000000000040000b4d9a39cc60000000000000000040000800000000000000000000000000400008000000000,true⟩⟩⟩
theorem q194xContractValid : q194xContract.Valid 4 := ⟨⟨q194xRead1Ok,q194xRead2Ok⟩,⟨q194xRead3Ok,q194xRead4Ok⟩,⟨q194xRead5Ok,q194xRead6Ok⟩,⟨q194xRead7Ok,q194xRead8Ok⟩,⟨⟨q194xRead9Ok,⟨q194xRead10Ok,q194xRead11Ok⟩⟩,⟨q194xRead12Ok,⟨q194xRead13Ok,q194xRead14Ok⟩⟩⟩,⟨q194xRead15Ok,q194xRead16Ok⟩,⟨q194xRead17Ok,q194xRead18Ok⟩⟩
def q194xLeft : Cubes := ⟨⟨⟨0x0400006000000000000000000000000004000000000000000000000000000000040000600000000000000000000000000400000000000000,true⟩,⟨0x040000c000000000000000000000000004000060000000000000000000000000040000c00000000000000000000000000400006000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400008000000000000000000000000004000080000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000c0000000000000000000000000040000c0000000000000000000000000040000400000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x040000098a5a019c00000000000000000400000de199c0d70000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000074cf7f4a8500000000000000000400003dca52489d00000000000000000400008712fc59ca0000000000000000040000500dcf57e2,true⟩⟩⟩
def q194xRight : Cubes := ⟨⟨⟨0x0400006000000000000000000000000004000000000000000000000000000000040000600000000000000000000000000400000000000000,true⟩,⟨0x040000c000000000000000000000000004000060000000000000000000000000040000c00000000000000000000000000400006000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000c0000000000000000000000000040000c0000000000000000000000000040000400000000000000000000000000400004000000000,true⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040000800000000000000000000000000400008000000000,true⟩⟩,⟨⟨0x040000098a5a019c00000000000000000400000de199c0d70000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000074cf7f4a8500000000000000000400003dca52489d00000000000000000400008712fc59ca0000000000000000040000500dcf57e2,true⟩⟩⟩
theorem q194xCheck : q194xContract.branchTo 4 .small q194xInput .k ⟨0x0400008000000000000000000000000004000080000000000000000000000000040000a0000000000000000000000000040000a000000000,true⟩ ⟨0x0400004e5604189600000000000000000400004e5604189600000000000000000400002978d4fdf500000000000000000400002978d4fdf5,true⟩ q194xLeft q194xRight = true := by decide +kernel
theorem q194xDone (hl : Solved p12 .small 82 4 q194xLeft) (hr : Solved p12 .small 82 4 q194xRight) : Solved p12 .small 83 4 q194xInput := q194xContractValid.branchTo q194xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
