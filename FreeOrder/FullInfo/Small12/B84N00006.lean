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
private def q219xRead1 : Source := ((Grid.page0.discount.pull 2 0x0).append 2 (Grid.page3072.discount.slice 0 1))
private theorem q219xRead1Ok : q219xRead1.Valid 3 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x0).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q219xRead2 : Source := ((Grid.page3072.discount.pull 2 0x0).append 2 (Grid.page6144.discount.slice 0 1))
private theorem q219xRead2Ok : q219xRead2.Valid 3 Sample.v :=
  ((Grid.verified3072.1.pullFull 2 0x0).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q219xRead3 : Source := (Grid.page0.discount.pull 3 0x28c0000)
private theorem q219xRead3Ok : q219xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x28c0000)
private def q219xRead4 : Source := (Grid.page0.discount.pull 3 0x2900201)
private theorem q219xRead4Ok : q219xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x2900201)
private def q219xRead5 : Source := ((Grid.page0.discount.pull 2 0x0).append 2 (Grid.page512.discount.slice 209 1))
private theorem q219xRead5Ok : q219xRead5.Valid 3 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x0).append (Grid.verified512.1.slice (i:=209) (m:=1) (by decide +kernel)))
private def q219xRead6 : Source := ((Grid.page0.discount.pull 2 0x201).append 2 (Grid.page512.discount.slice 210 1))
private theorem q219xRead6Ok : q219xRead6.Valid 3 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x201).append (Grid.verified512.1.slice (i:=210) (m:=1) (by decide +kernel)))
private def q219xRead7 : Source := ((Grid.page0.discount.pull 2 0x0).append 2 (Grid.page1024.discount.slice 81 1))
private theorem q219xRead7Ok : q219xRead7.Valid 3 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x0).append (Grid.verified1024.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q219xRead8 : Source := (((Grid.page3072.discount.slice 0 1).append 1 (Grid.page2048.discount.slice 409 1)).append 2 (Grid.page5120.discount.slice 358 1))
private theorem q219xRead8Ok : q219xRead8.Valid 3 Sample.v :=
  (((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=409) (m:=1) (by decide +kernel))).append (Grid.verified5120.1.slice (i:=358) (m:=1) (by decide +kernel)))
private def q219xRead9 : Source := ((Grid.aux0.phi.slice 0 1).append 1 (Grid.aux512.phi.pull 2 0x13266))
private theorem q219xRead9Ok : q219xRead9.Valid 3 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 2 0x13266 (by decide +kernel)))
private def q219xRead10 : Source := ((Grid.aux0.dphi.slice 0 1).append 1 (Grid.aux512.dphi.pull 2 0x13266))
private theorem q219xRead10Ok : q219xRead10.Valid 3 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0x13266 (by decide +kernel)))
private def q219xRead11 : Source := ((Grid.aux0.dphi.slice 1 1).append 1 (Grid.aux512.dphi.pull 2 0x13467))
private theorem q219xRead11Ok : q219xRead11.Valid 3 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0x13467 (by decide +kernel)))
private def q219xRead12 : Source := ((Grid.aux768.phi.slice 215 1).append 1 (Grid.aux1792.phi.pull 2 0x15cae))
private theorem q219xRead12Ok : q219xRead12.Valid 3 Sample.phi :=
  ((Grid.certified768.phi.slice (i:=215) (m:=1) (by decide +kernel)).append (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel)))
private def q219xRead13 : Source := ((Grid.aux768.dphi.slice 215 1).append 1 (Grid.aux1792.dphi.pull 2 0x15cae))
private theorem q219xRead13Ok : q219xRead13.Valid 3 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=215) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel)))
private def q219xRead14 : Source := ((Grid.aux768.dphi.slice 216 1).append 1 (Grid.aux1792.dphi.pull 2 0x15eaf))
private theorem q219xRead14Ok : q219xRead14.Valid 3 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=216) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel)))
private def q219xRead15 : Source := ((Grid.aux0.sinc.slice 0 1).append 1 (Grid.aux512.sinc.pull 2 0x13266))
private theorem q219xRead15Ok : q219xRead15.Valid 3 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 2 0x13266 (by decide +kernel)))
private def q219xRead16 : Source := ((Grid.aux768.sinc.slice 216 1).append 1 (Grid.aux1792.sinc.pull 2 0x15eaf))
private theorem q219xRead16Ok : q219xRead16.Valid 3 Sample.sinc :=
  ((Grid.certified768.sinc.slice (i:=216) (m:=1) (by decide +kernel)).append (Grid.certified1792.sinc.short 2 0x15eaf (by decide +kernel)))
private def q219xRead17 : Source := ((Grid.aux0.th.slice 0 1).append 1 (Grid.aux512.th.pull 2 0x13266))
private theorem q219xRead17Ok : q219xRead17.Valid 3 Sample.th :=
  ((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 2 0x13266 (by decide +kernel)))
private def q219xRead18 : Source := ((Grid.aux768.th.slice 216 1).append 1 (Grid.aux1792.th.pull 2 0x15eaf))
private theorem q219xRead18Ok : q219xRead18.Valid 3 Sample.th :=
  ((Grid.certified768.th.slice (i:=216) (m:=1) (by decide +kernel)).append (Grid.certified1792.th.short 2 0x15eaf (by decide +kernel)))
def q219xInput : Cubes := ⟨⟨⟨0x040000c0000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000180000000000000000000000000040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400008a9caaaaaa0000000000000000040000800000000000000000000000000400000000000000,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400008000000000,true⟩⟩,⟨⟨0x0400000126dc1bd80000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000c1da11b61a00000000000000000400008712fc59ca00000000000000000400008712fc59ca,true⟩⟩⟩
def q219xContract : ContractData := ⟨⟨q219xRead1,q219xRead2⟩,⟨⟨0x0400000a300000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q219xRead3,q219xRead4⟩⟩,⟨⟨0x0400002d100000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q219xRead5,q219xRead6⟩⟩,⟨0x04000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q219xRead7,q219xRead8⟩,⟨⟨q219xRead9,⟨q219xRead10,q219xRead11⟩⟩,⟨q219xRead12,⟨q219xRead13,q219xRead14⟩⟩⟩,⟨q219xRead15,q219xRead16⟩,⟨q219xRead17,q219xRead18⟩,⟨⟨0x04000112f169f00b0000000000000000040001000000000000000000000000000400010000000000,0x0400026589d9d0390000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x0400012e7315a0ea00000000000000000400010aaaaaaaa800000000000000000400010aaaaaaaa8,0x040002a3ea7fa57f000000000000000004000226f5c5e3fb00000000000000000400024390d9da5c⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x040001d8cd45f49d0000000000000000040002000000000000000000000000000400010000000000⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000b4d22930ac0000000000000000040000b4d9a39cc600000000000000000400008000000000,true⟩⟩⟩
theorem q219xContractValid : q219xContract.Valid 3 := ⟨⟨q219xRead1Ok,q219xRead2Ok⟩,⟨q219xRead3Ok,q219xRead4Ok⟩,⟨q219xRead5Ok,q219xRead6Ok⟩,⟨q219xRead7Ok,q219xRead8Ok⟩,⟨⟨q219xRead9Ok,⟨q219xRead10Ok,q219xRead11Ok⟩⟩,⟨q219xRead12Ok,⟨q219xRead13Ok,q219xRead14Ok⟩⟩⟩,⟨q219xRead15Ok,q219xRead16Ok⟩,⟨q219xRead17Ok,q219xRead18Ok⟩⟩
def q219xLeft : Cubes := ⟨⟨⟨0x040000c0000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000120000000000000000000000000040000600000000000000000000000000400006000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400008a9caaaaaa0000000000000000040000800000000000000000000000000400000000000000,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400008000000000,true⟩⟩,⟨⟨0x04000004e6a8be220000000000000000040000098a5a019c00000000000000000400000000000000,true⟩,⟨0x040000b32d887024000000000000000004000074cf7f4a8500000000000000000400008712fc59ca,true⟩⟩⟩
def q219xRight : Cubes := ⟨⟨⟨0x04000120000000000000000000000000040000600000000000000000000000000400006000000000,true⟩,⟨0x04000180000000000000000000000000040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400008a9caaaaaa0000000000000000040000800000000000000000000000000400000000000000,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400008000000000,true⟩⟩,⟨⟨0x04000004e6a8be220000000000000000040000098a5a019c00000000000000000400000000000000,true⟩,⟨0x040000b32d887024000000000000000004000074cf7f4a8500000000000000000400008712fc59ca,true⟩⟩⟩
theorem q219xCheck : q219xContract.branchTo 3 .small q219xInput .r ⟨0x0400007563555556000000000000000004000080000000000000000000000000040000a000000000,true⟩ ⟨0x0400004e5604189600000000000000000400004e5604189600000000000000000400002978d4fdf5,true⟩ q219xLeft q219xRight = true := by decide +kernel
theorem q219xDone (hl : Solved p12 .small 83 3 q219xLeft) (hr : Solved p12 .small 83 3 q219xRight) : Solved p12 .small 84 3 q219xInput := q219xContractValid.branchTo q219xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
