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
private def q184xRead1 : Source := (Grid.page1536.discount.pull 3 0x0)
private theorem q184xRead1Ok : q184xRead1.Valid 3 Sample.v :=
  (Grid.verified1536.1.pullFull 3 0x0)
private def q184xRead2 : Source := (Grid.page3072.discount.pull 3 0x0)
private theorem q184xRead2Ok : q184xRead2.Valid 3 Sample.v :=
  (Grid.verified3072.1.pullFull 3 0x0)
private def q184xRead3 : Source := (Grid.page0.discount.pull 3 0x0)
private theorem q184xRead3Ok : q184xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x0)
private def q184xRead4 : Source := (Grid.page0.discount.pull 3 0x40201)
private theorem q184xRead4Ok : q184xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x40201)
private def q184xRead5 : Source := (Grid.page0.discount.pull 3 0x18cc663)
private theorem q184xRead5Ok : q184xRead5.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x18cc663)
private def q184xRead6 : Source := (Grid.page0.discount.pull 3 0x190c864)
private theorem q184xRead6Ok : q184xRead6.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x190c864)
private def q184xRead7 : Source := (((Grid.page1024.discount.slice 20 1).append 1 (Grid.page512.discount.slice 40 1)).append 2 (Grid.page0.discount.slice 61 1))
private theorem q184xRead7Ok : q184xRead7.Valid 3 Sample.v :=
  (((Grid.verified1024.1.slice (i:=20) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=40) (m:=1) (by decide +kernel))).append (Grid.verified0.1.slice (i:=61) (m:=1) (by decide +kernel)))
private def q184xRead8 : Source := (((Grid.page3072.discount.slice 0 1).append 1 (Grid.page2560.discount.slice 204 1)).append 2 (Grid.page2048.discount.slice 409 1))
private theorem q184xRead8Ok : q184xRead8.Valid 3 Sample.v :=
  (((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=204) (m:=1) (by decide +kernel))).append (Grid.verified2048.1.slice (i:=409) (m:=1) (by decide +kernel)))
private def q184xRead9 : Source := (((Grid.aux0.phi.slice 0 1).append 1 (Grid.aux256.phi.slice 51 1)).append 2 (Grid.aux512.phi.slice 102 1))
private theorem q184xRead9Ok : q184xRead9.Valid 3 Sample.phi :=
  (((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.slice (i:=51) (m:=1) (by decide +kernel))).append (Grid.certified512.phi.slice (i:=102) (m:=1) (by decide +kernel)))
private def q184xRead10 : Source := (((Grid.aux0.dphi.slice 0 1).append 1 (Grid.aux256.dphi.slice 51 1)).append 2 (Grid.aux512.dphi.slice 102 1))
private theorem q184xRead10Ok : q184xRead10.Valid 3 Sample.dphi :=
  (((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=51) (m:=1) (by decide +kernel))).append (Grid.certified512.dphi.slice (i:=102) (m:=1) (by decide +kernel)))
private def q184xRead11 : Source := (((Grid.aux0.dphi.slice 1 1).append 1 (Grid.aux256.dphi.slice 52 1)).append 2 (Grid.aux512.dphi.slice 103 1))
private theorem q184xRead11Ok : q184xRead11.Valid 3 Sample.dphi :=
  (((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=52) (m:=1) (by decide +kernel))).append (Grid.certified512.dphi.slice (i:=103) (m:=1) (by decide +kernel)))
private def q184xRead12 : Source := (((Grid.aux256.phi.slice 235 1).append 1 (Grid.aux768.phi.slice 215 1)).append 2 (Grid.aux1280.phi.slice 194 1))
private theorem q184xRead12Ok : q184xRead12.Valid 3 Sample.phi :=
  (((Grid.certified256.phi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.slice (i:=215) (m:=1) (by decide +kernel))).append (Grid.certified1280.phi.slice (i:=194) (m:=1) (by decide +kernel)))
private def q184xRead13 : Source := (((Grid.aux256.dphi.slice 235 1).append 1 (Grid.aux768.dphi.slice 215 1)).append 2 (Grid.aux1280.dphi.slice 194 1))
private theorem q184xRead13Ok : q184xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=215) (m:=1) (by decide +kernel))).append (Grid.certified1280.dphi.slice (i:=194) (m:=1) (by decide +kernel)))
private def q184xRead14 : Source := (((Grid.aux256.dphi.slice 236 1).append 1 (Grid.aux768.dphi.slice 216 1)).append 2 (Grid.aux1280.dphi.slice 195 1))
private theorem q184xRead14Ok : q184xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=216) (m:=1) (by decide +kernel))).append (Grid.certified1280.dphi.slice (i:=195) (m:=1) (by decide +kernel)))
private def q184xRead15 : Source := (((Grid.aux0.sinc.slice 0 1).append 1 (Grid.aux256.sinc.slice 51 1)).append 2 (Grid.aux512.sinc.slice 102 1))
private theorem q184xRead15Ok : q184xRead15.Valid 3 Sample.sinc :=
  (((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified256.sinc.slice (i:=51) (m:=1) (by decide +kernel))).append (Grid.certified512.sinc.slice (i:=102) (m:=1) (by decide +kernel)))
private def q184xRead16 : Source := (((Grid.aux256.sinc.slice 236 1).append 1 (Grid.aux768.sinc.slice 216 1)).append 2 (Grid.aux1280.sinc.slice 195 1))
private theorem q184xRead16Ok : q184xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified256.sinc.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=216) (m:=1) (by decide +kernel))).append (Grid.certified1280.sinc.slice (i:=195) (m:=1) (by decide +kernel)))
private def q184xRead17 : Source := (((Grid.aux0.th.slice 0 1).append 1 (Grid.aux256.th.slice 51 1)).append 2 (Grid.aux512.th.slice 102 1))
private theorem q184xRead17Ok : q184xRead17.Valid 3 Sample.th :=
  (((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified256.th.slice (i:=51) (m:=1) (by decide +kernel))).append (Grid.certified512.th.slice (i:=102) (m:=1) (by decide +kernel)))
private def q184xRead18 : Source := (((Grid.aux256.th.slice 236 1).append 1 (Grid.aux768.th.slice 216 1)).append 2 (Grid.aux1280.th.slice 195 1))
private theorem q184xRead18Ok : q184xRead18.Valid 3 Sample.th :=
  (((Grid.certified256.th.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified768.th.slice (i:=216) (m:=1) (by decide +kernel))).append (Grid.certified1280.th.slice (i:=195) (m:=1) (by decide +kernel)))
def q184xInput : Cubes := ⟨⟨⟨0x04000060000000000000000000000000040000600000000000000000000000000400006000000000,true⟩,⟨0x040000c0000000000000000000000000040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x04000080000000000000000000000000040000400000000000000000000000000400000000000000,true⟩,⟨0x040000c0000000000000000000000000040000800000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x040000098a5a019c0000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000074cf7f4a8500000000000000000400008712fc59ca00000000000000000400008712fc59ca,true⟩⟩⟩
def q184xContract : ContractData := ⟨⟨q184xRead1,q184xRead2⟩,⟨⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q184xRead3,q184xRead4⟩⟩,⟨⟨0x04000006300000000000000000000000040000063000000000000000000000000400000630000000,true⟩,⟨q184xRead5,q184xRead6⟩⟩,⟨0x04000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q184xRead7,q184xRead8⟩,⟨⟨q184xRead9,⟨q184xRead10,q184xRead11⟩⟩,⟨q184xRead12,⟨q184xRead13,q184xRead14⟩⟩⟩,⟨q184xRead15,q184xRead16⟩,⟨q184xRead17,q184xRead18⟩,⟨⟨0x0400016e56d9e24d00000000000000000400015997545594000000000000000004000149870c3189,0x040021d5f9344580000000000000000004000439e6b37d35000000000000000004000280cb3e2858⟩,⟨0x0400010caaa8350300000000000000000400011ca3ae514300000000000000000400012c7bce718f,0x04000226f5c5e3fb0000000000000000040002356ff340ee00000000000000000400024390d9da5c⟩,⟨0x04000155555555550000000000000000040002000000000000000000000000000400010000000000,0x04000200000000000000000000000000040004000000000000000000000000000400010000000000⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x0400009c9eee7db000000000000000000400007ff855616300000000000000000400005a827999fc,true⟩⟩⟩
theorem q184xContractValid : q184xContract.Valid 3 := ⟨⟨q184xRead1Ok,q184xRead2Ok⟩,⟨q184xRead3Ok,q184xRead4Ok⟩,⟨q184xRead5Ok,q184xRead6Ok⟩,⟨q184xRead7Ok,q184xRead8Ok⟩,⟨⟨q184xRead9Ok,⟨q184xRead10Ok,q184xRead11Ok⟩⟩,⟨q184xRead12Ok,⟨q184xRead13Ok,q184xRead14Ok⟩⟩⟩,⟨q184xRead15Ok,q184xRead16Ok⟩,⟨q184xRead17Ok,q184xRead18Ok⟩⟩
def q184xLeft : Cubes := ⟨⟨⟨0x04000060000000000000000000000000040000600000000000000000000000000400006000000000,true⟩,⟨0x040000c0000000000000000000000000040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x04000080000000000000000000000000040000400000000000000000000000000400000000000000,true⟩,⟨0x040000c0000000000000000000000000040000800000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x040000098a5a019c000000000000000004000004a6764fd100000000000000000400000000000000,true⟩,⟨0x0400003f2ceca6100000000000000000040000412ed67a61000000000000000004000043897e2ce5,true⟩⟩⟩
def q184xRight : Cubes := ⟨⟨⟨0x04000060000000000000000000000000040000600000000000000000000000000400006000000000,true⟩,⟨0x040000c0000000000000000000000000040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x04000080000000000000000000000000040000400000000000000000000000000400000000000000,true⟩,⟨0x040000c0000000000000000000000000040000800000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x0400003f2ceca6100000000000000000040000412ed67a61000000000000000004000043897e2ce5,true⟩,⟨0x04000074cf7f4a8500000000000000000400007db736a4f200000000000000000400008712fc59ca,true⟩⟩⟩
theorem q184xCheck : q184xContract.branchTo 3 .small q184xInput .b ⟨0x04000050000000000000000000000000040000500000000000000000000000000400005000000000,true⟩ ⟨0x0400003be76c8b4500000000000000000400002978d4fdf50000000000000000040000170a3d70a4,true⟩ q184xLeft q184xRight = true := by decide +kernel
theorem q184xDone (hl : Solved p12 .small 81 3 q184xLeft) (hr : Solved p12 .small 81 3 q184xRight) : Solved p12 .small 82 3 q184xInput := q184xContractValid.branchTo q184xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
