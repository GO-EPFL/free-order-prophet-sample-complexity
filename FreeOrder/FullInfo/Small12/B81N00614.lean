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
private def q163xRead1 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 256 1)).append 2 (Grid.page1536.discount.slice 0 1))
private theorem q163xRead1Ok : q163xRead1.Valid 3 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q163xRead2 : Source := (((Grid.page512.discount.slice 256 1).append 1 (Grid.page1536.discount.slice 0 1)).append 2 (Grid.page2048.discount.slice 256 1))
private theorem q163xRead2Ok : q163xRead2.Valid 3 Sample.v :=
  (((Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified2048.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q163xRead3 : Source := (Grid.page0.discount.pull 3 0x0)
private theorem q163xRead3Ok : q163xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x0)
private def q163xRead4 : Source := (Grid.page0.discount.pull 3 0x40201)
private theorem q163xRead4Ok : q163xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x40201)
private def q163xRead5 : Source := (Grid.page0.discount.pull 3 0x18c0000)
private theorem q163xRead5Ok : q163xRead5.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x18c0000)
private def q163xRead6 : Source := (Grid.page0.discount.pull 3 0x1900201)
private theorem q163xRead6Ok : q163xRead6.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x1900201)
private def q163xRead7 : Source := (((Grid.page0.discount.slice 153 1).append 1 (Grid.page512.discount.slice 102 1)).append 2 (Grid.page1024.discount.slice 358 1))
private theorem q163xRead7Ok : q163xRead7.Valid 3 Sample.v :=
  (((Grid.verified0.1.slice (i:=153) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=102) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=358) (m:=1) (by decide +kernel)))
private def q163xRead8 : Source := ((Grid.aux512.phi.slice 102 1).append 1 (Grid.aux768.phi.pull 2 0x13299))
private theorem q163xRead8Ok : q163xRead8.Valid 3 Sample.phi :=
  ((Grid.certified512.phi.slice (i:=102) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.short 2 0x13299 (by decide +kernel)))
private def q163xRead9 : Source := ((Grid.aux512.dphi.slice 102 1).append 1 (Grid.aux768.dphi.pull 2 0x13299))
private theorem q163xRead9Ok : q163xRead9.Valid 3 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=102) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.short 2 0x13299 (by decide +kernel)))
private def q163xRead10 : Source := ((Grid.aux512.dphi.slice 103 1).append 1 (Grid.aux768.dphi.pull 2 0x1349a))
private theorem q163xRead10Ok : q163xRead10.Valid 3 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=103) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.short 2 0x1349a (by decide +kernel)))
private def q163xRead11 : Source := (((Grid.aux768.phi.slice 0 1).append 1 (Grid.aux1536.phi.slice 0 1)).append 2 (Grid.aux1792.phi.slice 174 1))
private theorem q163xRead11Ok : q163xRead11.Valid 3 Sample.phi :=
  (((Grid.certified768.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel)))
private def q163xRead12 : Source := (((Grid.aux768.dphi.slice 0 1).append 1 (Grid.aux1536.dphi.slice 0 1)).append 2 (Grid.aux1792.dphi.slice 174 1))
private theorem q163xRead12Ok : q163xRead12.Valid 3 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel)))
private def q163xRead13 : Source := (((Grid.aux768.dphi.slice 1 1).append 1 (Grid.aux1536.dphi.slice 1 1)).append 2 (Grid.aux1792.dphi.slice 175 1))
private theorem q163xRead13Ok : q163xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel)))
private def q163xRead14 : Source := ((Grid.aux512.sinc.slice 102 1).append 1 (Grid.aux768.sinc.pull 2 0x13299))
private theorem q163xRead14Ok : q163xRead14.Valid 3 Sample.sinc :=
  ((Grid.certified512.sinc.slice (i:=102) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.short 2 0x13299 (by decide +kernel)))
private def q163xRead15 : Source := (((Grid.aux768.sinc.slice 1 1).append 1 (Grid.aux1536.sinc.slice 1 1)).append 2 (Grid.aux1792.sinc.slice 175 1))
private theorem q163xRead15Ok : q163xRead15.Valid 3 Sample.sinc :=
  (((Grid.certified768.sinc.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.certified1792.sinc.slice (i:=175) (m:=1) (by decide +kernel)))
private def q163xRead16 : Source := ((Grid.aux512.th.slice 102 1).append 1 (Grid.aux768.th.pull 2 0x13299))
private theorem q163xRead16Ok : q163xRead16.Valid 3 Sample.th :=
  ((Grid.certified512.th.slice (i:=102) (m:=1) (by decide +kernel)).append (Grid.certified768.th.short 2 0x13299 (by decide +kernel)))
private def q163xRead17 : Source := (((Grid.aux768.th.slice 1 1).append 1 (Grid.aux1536.th.slice 1 1)).append 2 (Grid.aux1792.th.slice 175 1))
private theorem q163xRead17Ok : q163xRead17.Valid 3 Sample.th :=
  (((Grid.certified768.th.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.certified1792.th.slice (i:=175) (m:=1) (by decide +kernel)))
def q163xInput : Cubes := ⟨⟨⟨0x04000060000000000000000000000000040000300000000000000000000000000400000000000000,true⟩,⟨0x04000090000000000000000000000000040000600000000000000000000000000400003000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000c0000000000000000000000000040000c00000000000000000000000000400008000000000,true⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400000eaf3e198a0000000000000000040000155daa6a8200000000000000000400000de199c0d7,true⟩,⟨0x0400006c558744b8000000000000000004000035505a42d000000000000000000400003dca52489d,true⟩⟩⟩
def q163xContract : ContractData := ⟨⟨q163xRead1,q163xRead2⟩,⟨⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q163xRead3,q163xRead4⟩⟩,⟨⟨0x04000006300000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q163xRead5,q163xRead6⟩⟩,⟨0x04000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q163xRead3,q163xRead7⟩,⟨⟨q163xRead8,⟨q163xRead9,q163xRead10⟩⟩,⟨q163xRead11,⟨q163xRead12,q163xRead13⟩⟩⟩,⟨q163xRead14,q163xRead15⟩,⟨q163xRead16,q163xRead17⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x0400010aaaaaaaa800000000000000000400010aaaaaaaa800000000000000000400010aaaaaaaa8,0x040001f1fdad5f150000000000000000040001ca9b576a0e0000000000000000040001b2aa6d6393⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400019999999994,0x04000155555555560000000000000000040001555555555600000000000000000400020000000000⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000b4a3b74c900000000000000000040000b4a3b74c9000000000000000000400008ef97f5a2f,true⟩⟩⟩
theorem q163xContractValid : q163xContract.Valid 3 := ⟨⟨q163xRead1Ok,q163xRead2Ok⟩,⟨q163xRead3Ok,q163xRead4Ok⟩,⟨q163xRead5Ok,q163xRead6Ok⟩,⟨q163xRead3Ok,q163xRead7Ok⟩,⟨⟨q163xRead8Ok,⟨q163xRead9Ok,q163xRead10Ok⟩⟩,⟨q163xRead11Ok,⟨q163xRead12Ok,q163xRead13Ok⟩⟩⟩,⟨q163xRead14Ok,q163xRead15Ok⟩,⟨q163xRead16Ok,q163xRead17Ok⟩⟩
def q163xLeft : Cubes := ⟨⟨⟨0x04000060000000000000000000000000040000300000000000000000000000000400000000000000,true⟩,⟨0x04000090000000000000000000000000040000600000000000000000000000000400003000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x04000063d70a3d70000000000000000004000063d70a3d70000000000000000004000063d70a3d70,true⟩⟩,⟨⟨0x040000c0000000000000000000000000040000c00000000000000000000000000400008000000000,true⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040000a000000002,true⟩⟩,⟨⟨0x04000011b6831a120000000000000000040000155daa6a82000000000000000004000010be75e60f,true⟩,⟨0x0400005365416da8000000000000000004000035505a42d000000000000000000400001981425f27,true⟩⟩⟩
def q163xRight : Cubes := ⟨⟨⟨0x04000060000000000000000000000000040000300000000000000000000000000400000000000000,true⟩,⟨0x04000090000000000000000000000000040000600000000000000000000000000400003000000000,true⟩⟩,⟨⟨0x04000063d70a3d70000000000000000004000063d70a3d70000000000000000004000063d70a3d70,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000c0000000000000000000000000040000c00000000000000000000000000400008000000000,true⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040000a000000002,true⟩⟩,⟨⟨0x04000011b6831a120000000000000000040000155daa6a82000000000000000004000010be75e60f,true⟩,⟨0x0400005365416da8000000000000000004000035505a42d000000000000000000400001981425f27,true⟩⟩⟩
theorem q163xCheck : q163xContract.branchTo 3 .small q163xInput .a ⟨0x04000040000000000000000000000000040000400000000000000000000000000400002800000002,true⟩ ⟨0x0400004e5604189600000000000000000400004e56041896000000000000000004000032b020c49e,true⟩ q163xLeft q163xRight = true := by decide +kernel
theorem q163xDone (hl : Solved p12 .small 80 3 q163xLeft) (hr : Solved p12 .small 80 3 q163xRight) : Solved p12 .small 81 3 q163xInput := q163xContractValid.branchTo q163xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
