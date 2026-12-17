import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q6xRead1 : Source := (((Grid.page512.discount.slice 256 1).append 1 (Grid.page0.discount.slice 384 1)).append 2 ((Grid.page1536.discount.slice 0 1).append 1 (Grid.page2560.discount.slice 128 1)))
private theorem q6xRead1Ok : q6xRead1.Valid 4 Sample.v :=
  (((Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel))).append ((Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=128) (m:=1) (by decide +kernel))))
private def q6xRead2 : Source := (((Grid.page512.discount.pull 2 0x81c0).append 2 (Grid.page1536.discount.slice 384 1)).append 3 (Grid.page3072.discount.slice 0 1))
private theorem q6xRead2Ok : q6xRead2.Valid 4 Sample.v :=
  (((Grid.verified512.1.pullFull 2 0x81c0).append (Grid.verified1536.1.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q6xRead3 : Source := (Grid.page0.discount.pull 4 0x200000000)
private theorem q6xRead3Ok : q6xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x200000000)
private def q6xRead4 : Source := (Grid.page0.discount.pull 4 0x208040201)
private theorem q6xRead4Ok : q6xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x208040201)
private def q6xRead5 : Source := ((Grid.page0.discount.pull 3 0x18c0000).append 3 (Grid.page512.discount.slice 79 1))
private theorem q6xRead5Ok : q6xRead5.Valid 4 Sample.v :=
  ((Grid.verified0.1.pullFull 3 0x18c0000).append (Grid.verified512.1.slice (i:=79) (m:=1) (by decide +kernel)))
private def q6xRead6 : Source := ((Grid.page0.discount.pull 3 0x1900201).append 3 (Grid.page512.discount.slice 80 1))
private theorem q6xRead6Ok : q6xRead6.Valid 4 Sample.v :=
  ((Grid.verified0.1.pullFull 3 0x1900201).append (Grid.verified512.1.slice (i:=80) (m:=1) (by decide +kernel)))
private def q6xRead7 : Source := (((Grid.page0.discount.pull 2 0x114).append 2 (Grid.page512.discount.slice 409 1)).append 3 (Grid.page2048.discount.slice 25 1))
private theorem q6xRead7Ok : q6xRead7.Valid 4 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x114).append (Grid.verified512.1.slice (i:=409) (m:=1) (by decide +kernel))).append (Grid.verified2048.1.slice (i:=25) (m:=1) (by decide +kernel)))
private def q6xRead8 : Source := (((Grid.page512.discount.slice 217 1).append 1 (Grid.page0.discount.slice 76 1)).append 2 ((Grid.page1536.discount.slice 76 1).append 1 (Grid.page2560.discount.slice 204 1)))
private theorem q6xRead8Ok : q6xRead8.Valid 4 Sample.v :=
  (((Grid.verified512.1.slice (i:=217) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=76) (m:=1) (by decide +kernel))).append ((Grid.verified1536.1.slice (i:=76) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=204) (m:=1) (by decide +kernel))))
private def q6xRead9 : Source := ((Grid.aux0.phi.slice 230 1).append 1 (Grid.aux256.phi.pull 3 0xcc66f3))
private theorem q6xRead9Ok : q6xRead9.Valid 4 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=230) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.short 3 0xcc66f3 (by decide +kernel)))
private def q6xRead10 : Source := ((Grid.aux0.dphi.slice 230 1).append 1 (Grid.aux256.dphi.pull 3 0xcc66f3))
private theorem q6xRead10Ok : q6xRead10.Valid 4 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=230) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 3 0xcc66f3 (by decide +kernel)))
private def q6xRead11 : Source := ((Grid.aux0.dphi.slice 231 1).append 1 (Grid.aux256.dphi.pull 3 0xd068f4))
private theorem q6xRead11Ok : q6xRead11.Valid 4 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=231) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 3 0xd068f4 (by decide +kernel)))
private def q6xRead12 : Source := ((Grid.aux256.phi.slice 235 1).append 1 (Grid.aux512.phi.pull 3 0x198cc40))
private theorem q6xRead12Ok : q6xRead12.Valid 4 Sample.phi :=
  ((Grid.certified256.phi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 3 0x198cc40 (by decide +kernel)))
private def q6xRead13 : Source := ((Grid.aux256.dphi.slice 235 1).append 1 (Grid.aux512.dphi.pull 3 0x198cc40))
private theorem q6xRead13Ok : q6xRead13.Valid 4 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0x198cc40 (by decide +kernel)))
private def q6xRead14 : Source := ((Grid.aux256.dphi.slice 236 1).append 1 (Grid.aux512.dphi.pull 3 0x19cce41))
private theorem q6xRead14Ok : q6xRead14.Valid 4 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0x19cce41 (by decide +kernel)))
private def q6xRead15 : Source := ((Grid.aux0.sinc.slice 230 1).append 1 (Grid.aux256.sinc.pull 3 0xcc66f3))
private theorem q6xRead15Ok : q6xRead15.Valid 4 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=230) (m:=1) (by decide +kernel)).append (Grid.certified256.sinc.short 3 0xcc66f3 (by decide +kernel)))
private def q6xRead16 : Source := ((Grid.aux256.sinc.slice 236 1).append 1 (Grid.aux512.sinc.pull 3 0x19cce41))
private theorem q6xRead16Ok : q6xRead16.Valid 4 Sample.sinc :=
  ((Grid.certified256.sinc.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 3 0x19cce41 (by decide +kernel)))
private def q6xRead17 : Source := ((Grid.aux0.th.slice 230 1).append 1 (Grid.aux256.th.pull 3 0xcc66f3))
private theorem q6xRead17Ok : q6xRead17.Valid 4 Sample.th :=
  ((Grid.certified0.th.slice (i:=230) (m:=1) (by decide +kernel)).append (Grid.certified256.th.short 3 0xcc66f3 (by decide +kernel)))
private def q6xRead18 : Source := ((Grid.aux256.th.slice 236 1).append 1 (Grid.aux512.th.pull 3 0x19cce41))
private theorem q6xRead18Ok : q6xRead18.Valid 4 Sample.th :=
  ((Grid.certified256.th.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 3 0x19cce41 (by decide +kernel)))
def q6xInput : Cubes := ⟨⟨⟨0x040000a800000000000000000000000004000060000000000000000000000000040000180000000000000000000000000400003000000000,true⟩,⟨0x040000c000000000000000000000000004000078000000000000000000000000040000240000000000000000000000000400003c00000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15000000000000000004000063d70a3d7000000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400004000000000000000000000000004000040000000000000000000000000040000680000000000000000000000000400003000000000,true⟩,⟨0x0400005000000000000000000000000004000050000000000000000000000000040000700000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x0400006e951e9a4d0000000000000000040000324a1f084100000000000000000400000cfe5bf667000000000000000004000016c8576592,true⟩,⟨0x0400007db736a4f20000000000000000040000412ed67a61000000000000000004000013bb50985300000000000000000400002806e7abf1,true⟩⟩⟩
def q6xContract : ContractData := ⟨⟨q6xRead1,q6xRead2⟩,⟨⟨0x0400000400000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q6xRead3,q6xRead4⟩⟩,⟨⟨0x04000024f0000000000000000000000004000006300000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q6xRead5,q6xRead6⟩⟩,⟨0x0400021555555553000000000000000004000215555555530000000000000000040002906906906d00000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q6xRead7,q6xRead8⟩,⟨⟨q6xRead9,⟨q6xRead10,q6xRead11⟩⟩,⟨q6xRead12,⟨q6xRead13,q6xRead14⟩⟩⟩,⟨q6xRead15,q6xRead16⟩,⟨q6xRead17,q6xRead18⟩,⟨⟨0x04000159975455940000000000000000040001d5b54e8219000000000000000004000100000000000000000000000000040003562e2fc35d,0x040001921448d7a30000000000000000040002c274e73377000000000000000004000100000000000000000000000000040007eb2cea5a29⟩,⟨0x0400014cc2d4600b0000000000000000040001288a6e036e00000000000000000400014834834834000000000000000004000113a9cacf8f,0x040002356ff340ee0000000000000000040001fd991427170000000000000000040001aeaaa3416d0000000000000000040001d09107046b⟩,⟨0x0400033333333333000000000000000004000333333333330000000000000000040002492492492400000000000000000400040000000000,0x0400040000000000000000000000000004000400000000000000000000000000040002762762762800000000000000000400055555555556⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000652b5155240000000000000000040000652b515524000000000000000004000077a8b982d100000000000000000400005a7f6e868c,true⟩⟩⟩
theorem q6xContractValid : q6xContract.Valid 4 := ⟨⟨q6xRead1Ok,q6xRead2Ok⟩,⟨q6xRead3Ok,q6xRead4Ok⟩,⟨q6xRead5Ok,q6xRead6Ok⟩,⟨q6xRead7Ok,q6xRead8Ok⟩,⟨⟨q6xRead9Ok,⟨q6xRead10Ok,q6xRead11Ok⟩⟩,⟨q6xRead12Ok,⟨q6xRead13Ok,q6xRead14Ok⟩⟩⟩,⟨q6xRead15Ok,q6xRead16Ok⟩,⟨q6xRead17Ok,q6xRead18Ok⟩⟩
def q6xLeft : Cubes := ⟨⟨⟨0x040000a800000000000000000000000004000060000000000000000000000000040000180000000000000000000000000400003000000000,true⟩,⟨0x040000c000000000000000000000000004000078000000000000000000000000040000240000000000000000000000000400003c00000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x04000063d70a3d70000000000000000004000063d70a3d7000000000000000000400005851eb851e000000000000000004000063d70a3d70,true⟩⟩,⟨⟨0x0400004000000000000000000000000004000040000000000000000000000000040000680000000000000000000000000400003000000000,true⟩,⟨0x0400005000000000000000000000000004000050000000000000000000000000040000700000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x0400006e951e9a4d0000000000000000040000324a1f084100000000000000000400000e1f0e9709000000000000000004000016c8576592,true⟩,⟨0x0400007db736a4f20000000000000000040000412ed67a610000000000000000040000129aa0a5b000000000000000000400002806e7abf1,true⟩⟩⟩
def q6xRight : Cubes := ⟨⟨⟨0x040000a800000000000000000000000004000060000000000000000000000000040000180000000000000000000000000400003000000000,true⟩,⟨0x040000c000000000000000000000000004000078000000000000000000000000040000240000000000000000000000000400003c00000000,true⟩⟩,⟨⟨0x04000063d70a3d70000000000000000004000063d70a3d7000000000000000000400005851eb851e000000000000000004000063d70a3d70,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15000000000000000004000063d70a3d7000000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400004000000000000000000000000004000040000000000000000000000000040000680000000000000000000000000400003000000000,true⟩,⟨0x0400005000000000000000000000000004000050000000000000000000000000040000700000000000000000000000000400004000000000,true⟩⟩,⟨⟨0x0400006e951e9a4d0000000000000000040000324a1f084100000000000000000400000e1f0e9709000000000000000004000016c8576592,true⟩,⟨0x0400007db736a4f20000000000000000040000412ed67a610000000000000000040000129aa0a5b000000000000000000400002806e7abf1,true⟩⟩⟩
theorem q6xCheck : q6xContract.branchTo 4 .small q6xInput .a ⟨0x04000014000000000000000000000000040000140000000000000000000000000400000a0000000000000000000000000400001400000000,true⟩ ⟨0x0400001ba5e353f800000000000000000400001ba5e353f800000000000000000400000f6872b0200000000000000000040000170a3d70a4,true⟩ q6xLeft q6xRight = true := by decide +kernel
theorem q6xDone (hl : Solved p12 .small 74 4 q6xLeft) (hr : Solved p12 .small 74 4 q6xRight) : Solved p12 .small 75 4 q6xInput := q6xContractValid.branchTo q6xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
