import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q138xRead1 : Source := ((Grid.page6656.discount.slice 256 1).append 1 (Grid.page7680.discount.slice 0 1))
private theorem q138xRead1Ok : q138xRead1.Valid 2 Sample.v :=
  ((Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q138xRead2 : Source := ((Grid.page7680.discount.slice 0 1).append 1 (Grid.page8192.discount.slice 256 1))
private theorem q138xRead2Ok : q138xRead2.Valid 2 Sample.v :=
  ((Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified8192.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q138xRead3 : Source := (Grid.page512.discount.pull 2 0x12c78)
private theorem q138xRead3Ok : q138xRead3.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x12c78)
private def q138xRead4 : Source := (Grid.page512.discount.pull 2 0x12e79)
private theorem q138xRead4Ok : q138xRead4.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x12e79)
private def q138xRead5 : Source := (Grid.page1024.discount.pull 2 0x2fb52)
private theorem q138xRead5Ok : q138xRead5.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x2fb52)
private def q138xRead6 : Source := (Grid.page1024.discount.pull 2 0x2fd53)
private theorem q138xRead6Ok : q138xRead6.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x2fd53)
private def q138xRead7 : Source := ((Grid.page5632.discount.slice 346 1).append 1 (Grid.page6656.discount.slice 35 1))
private theorem q138xRead7Ok : q138xRead7.Valid 2 Sample.v :=
  ((Grid.verified5632.1.slice (i:=346) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=35) (m:=1) (by decide +kernel)))
private def q138xRead8 : Source := ((Grid.page6656.discount.slice 392 1).append 1 (Grid.page7680.discount.slice 106 1))
private theorem q138xRead8Ok : q138xRead8.Valid 2 Sample.v :=
  ((Grid.verified6656.1.slice (i:=392) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.slice (i:=106) (m:=1) (by decide +kernel)))
private def q138xRead9 : Source := (Grid.aux512.phi.pull 2 0x12c78)
private theorem q138xRead9Ok : q138xRead9.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x12c78 (by decide +kernel))
private def q138xRead10 : Source := (Grid.aux512.dphi.pull 2 0x12c78)
private theorem q138xRead10Ok : q138xRead10.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x12c78 (by decide +kernel))
private def q138xRead11 : Source := (Grid.aux512.dphi.pull 2 0x12e79)
private theorem q138xRead11Ok : q138xRead11.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x12e79 (by decide +kernel))
private def q138xRead12 : Source := (Grid.aux768.phi.pull 2 0x1b8a5)
private theorem q138xRead12Ok : q138xRead12.Valid 2 Sample.phi :=
  (Grid.certified768.phi.short 2 0x1b8a5 (by decide +kernel))
private def q138xRead13 : Source := (Grid.aux768.dphi.pull 2 0x1b8a5)
private theorem q138xRead13Ok : q138xRead13.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0x1b8a5 (by decide +kernel))
private def q138xRead14 : Source := (Grid.aux768.dphi.pull 2 0x1baa6)
private theorem q138xRead14Ok : q138xRead14.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0x1baa6 (by decide +kernel))
private def q138xRead15 : Source := (Grid.aux512.sinc.pull 2 0x12c78)
private theorem q138xRead15Ok : q138xRead15.Valid 2 Sample.sinc :=
  (Grid.certified512.sinc.short 2 0x12c78 (by decide +kernel))
private def q138xRead16 : Source := (Grid.aux768.sinc.pull 2 0x1baa6)
private theorem q138xRead16Ok : q138xRead16.Valid 2 Sample.sinc :=
  (Grid.certified768.sinc.short 2 0x1baa6 (by decide +kernel))
private def q138xRead17 : Source := (Grid.aux512.th.pull 2 0x12c78)
private theorem q138xRead17Ok : q138xRead17.Valid 2 Sample.th :=
  (Grid.certified512.th.short 2 0x12c78 (by decide +kernel))
private def q138xRead18 : Source := (Grid.aux768.th.pull 2 0x1baa6)
private theorem q138xRead18Ok : q138xRead18.Valid 2 Sample.th :=
  (Grid.certified768.th.short 2 0x1baa6 (by decide +kernel))
private def q138xRead19 : Source := ((Grid.page7168.discount.slice 128 1).append 1 (Grid.page7680.discount.slice 384 1))
private theorem q138xRead19Ok : q138xRead19.Valid 2 Sample.v :=
  ((Grid.verified7168.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q138xRead20 : Source := (Grid.aux512.phi.pull 2 0x13c7b)
private theorem q138xRead20Ok : q138xRead20.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x13c7b (by decide +kernel))
private def q138xRead21 : Source := (Grid.aux512.dphi.pull 2 0x13c7b)
private theorem q138xRead21Ok : q138xRead21.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x13c7b (by decide +kernel))
private def q138xRead22 : Source := (Grid.aux512.dphi.pull 2 0x13e7c)
private theorem q138xRead22Ok : q138xRead22.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x13e7c (by decide +kernel))
private def q138xRead23 : Source := ((Grid.page6656.price.slice 256 1).append 1 (Grid.page7680.price.slice 0 1))
private theorem q138xRead23Ok : q138xRead23.Valid 2 Sample.U :=
  ((Grid.verified6656.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified7680.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q138xRead24 : Source := ((Grid.page7680.price.slice 1 1).append 1 (Grid.page8192.price.slice 257 1))
private theorem q138xRead24Ok : q138xRead24.Valid 2 Sample.U :=
  ((Grid.verified7680.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified8192.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q138xRead25 : Source := ((Grid.page7168.price.slice 128 1).append 1 (Grid.page7680.price.slice 384 1))
private theorem q138xRead25Ok : q138xRead25.Valid 2 Sample.U :=
  ((Grid.verified7168.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified7680.2.slice (i:=384) (m:=1) (by decide +kernel)))
private def q138xRead26 : Source := ((Grid.page7168.price.slice 129 1).append 1 (Grid.page7680.price.slice 385 1))
private theorem q138xRead26Ok : q138xRead26.Valid 2 Sample.U :=
  ((Grid.verified7168.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified7680.2.slice (i:=385) (m:=1) (by decide +kernel)))
private def q138xRead27 : Source := (Grid.page512.discount.pull 2 0x16c24)
private theorem q138xRead27Ok : q138xRead27.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x16c24)
private def q138xRead28 : Source := (Grid.page0.discount.pull 2 0x1f4dd)
private theorem q138xRead28Ok : q138xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1f4dd)
private def q138xRead29 : Source := (Grid.aux512.psi.pull 2 0x13c7b)
private theorem q138xRead29Ok : q138xRead29.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x13c7b (by decide +kernel))
private def q138xRead30 : Source := (Grid.aux512.psi.pull 2 0x13e7c)
private theorem q138xRead30Ok : q138xRead30.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x13e7c (by decide +kernel))
private def q138xRead31 : Source := (Grid.aux512.psi.pull 2 0x12c78)
private theorem q138xRead31Ok : q138xRead31.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x12c78 (by decide +kernel))
private def q138xRead32 : Source := (Grid.aux768.psi.pull 2 0x1baa6)
private theorem q138xRead32Ok : q138xRead32.Valid 2 Sample.psi :=
  (Grid.certified768.psi.short 2 0x1baa6 (by decide +kernel))
private def q138xRead33 : Source := (Grid.page512.discount.pull 2 0x3b9a5)
private theorem q138xRead33Ok : q138xRead33.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x3b9a5)
private def q138xRead34 : Source := (Grid.page512.discount.pull 2 0x3eba3)
private theorem q138xRead34Ok : q138xRead34.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x3eba3)
private def q138xRead35 : Source := ((Grid.page1024.discount.slice 471 1).append 1 (Grid.page1536.discount.slice 169 1))
private theorem q138xRead35Ok : q138xRead35.Valid 2 Sample.v :=
  ((Grid.verified1024.1.slice (i:=471) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=169) (m:=1) (by decide +kernel)))
def q138xInput : Cubes := ⟨⟨⟨0x040001e0000000000000000000000000040001b000000000,true⟩,⟨0x04000210000000000000000000000000040001e000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005632aaaaaa00000000000000000400004cb1555554,true⟩,⟨0x04000080a5ffffff00000000000000000400007984ffffff,true⟩⟩,⟨⟨0x0400007f0af476f8000000000000000004000069b8dfa11f,true⟩,⟨0x04000096978a802f000000000000000004000086f3a75a75,true⟩⟩⟩
def q138xLeaf : LeafData := ⟨⟨⟨q138xRead1,q138xRead2⟩,⟨⟨0x040000296000000000000000000000000400002780000000,true⟩,⟨q138xRead3,q138xRead4⟩⟩,⟨⟨0x04000057d000000000000000000000000400005520000000,true⟩,⟨q138xRead5,q138xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q138xRead7,q138xRead8⟩,⟨⟨q138xRead9,⟨q138xRead10,q138xRead11⟩⟩,⟨q138xRead12,⟨q138xRead13,q138xRead14⟩⟩⟩,⟨q138xRead15,q138xRead16⟩,⟨q138xRead17,q138xRead18⟩,⟨⟨0x04000105d8f1ed1a00000000000000000400010877da1b4c,0x0400010a23bfac4b00000000000000000400010e9adbc207⟩,⟨0x040000f0ceca63f60000000000000000040000e8a86884cf,0x04000190a0f02f6f0000000000000000040001851b4148bc⟩,⟨0x040001fd6b58c8df00000000000000000400021b4de382c5,0x040002f84bfaed2f00000000000000000400031c6307a5d0⟩,⟨0x040000da62afc0930000000000000000040000dc35bc21bc,true⟩,⟨0x040000802f36e42600000000000000000400007c981d487b,true⟩⟩⟩,⟨⟨q138xRead19,(some ⟨⟨q138xRead20,⟨q138xRead21,q138xRead22⟩⟩,⟨q138xRead10,q138xRead14⟩,⟨⟨q138xRead9,⟨q138xRead10,q138xRead11⟩⟩,⟨q138xRead12,⟨q138xRead13,q138xRead14⟩⟩⟩⟩)⟩,⟨⟨q138xRead23,q138xRead24⟩,⟨q138xRead25,q138xRead26⟩,q138xRead27,q138xRead28,⟨0x04000125498c25c900000000000000000400012e5eb3bd33,0x0400012e5eb3e02e00000000000000000400013a1a6f6c23⟩,⟨0x04000147346ceb2900000000000000000400013142d0bd32,0x040001473472667700000000000000000400013142d58297⟩,⟨0x0400015e47e0ed89000000000000000004000147346d60eb,0x0400015e47e735c10000000000000000040001473472dc39⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000ce3fd7b7870000000000000000040000d07ea2d62a,0x040000dc61b551e40000000000000000040000ddc7b04c3d,0x040000dbff381cb60000000000000000040000dd9900cfd7,0x040000dbff381cb70000000000000000040000dd9900cfd8⟩,⟨0x0400008553068539000000000000000004000079555bad4b,0x0400009138ea24090000000000000000040000855306ae06,0x0400008b4c4437f800000000000000000400007f53d076e7,0x0400008b4c4437f900000000000000000400007f53d076e8⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000edaec937ea0000000000000000040000eb55ecaf3f,0x040000f57db4490b0000000000000000040000f3f919a88a,0x040000f1d4a110aa0000000000000000040000efea2caa0f,0x040000f1d4a110ab0000000000000000040000efea2caa10⟩⟩,⟨0x04000147346ceb2900000000000000000400013142d0bd32,0x0400015e47e735c10000000000000000040001473472dc39,0x040001529d9ba40000000000000000000400013c13d744e6,0x040001529d9ba40100000000000000000400013c13d744e7⟩,⟨0x04000cf9d4c7dcb2000000000000000004000b6373802553,0x0400175c3296c4b900000000000000000400144918351b7a,0x040011112c2b9968000000000000000004000eea4a4752e3,0x040011112c2b9969000000000000000004000eea4a4752e4⟩,⟨⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f,0x040002906906906d0000000000000000040002906906906d,0x040002906906906e0000000000000000040002906906906e⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,0x04000cf9d4c7dcb2000000000000000004000b6373802553,0x0400175c3296c4b900000000000000000400144918351b7a⟩⟩,(some ⟨⟨⟨q138xRead29,q138xRead30⟩,⟨q138xRead10,q138xRead14⟩,⟨⟨q138xRead9,⟨q138xRead10,q138xRead11⟩⟩,⟨q138xRead12,⟨q138xRead13,q138xRead14⟩⟩⟩,⟨q138xRead31,q138xRead32⟩,⟨0x040000e25d4cc6fb0000000000000000040000e3f11ef0fb,0x040000ebde98b31a0000000000000000040000ecc1f863a6⟩⟩,⟨0x040001369cc6229f0000000000000000040001224c690238,0x0400015cb450350c000000000000000004000145d02c0ed1,0x040001488ed8ba8000000000000000000400013308406d3d,0x040001488ed8ba8100000000000000000400013308406d3e⟩⟩)⟩
theorem q138xLeafValid : q138xLeaf.Valid 2 := ⟨⟨⟨q138xRead1Ok,q138xRead2Ok⟩,⟨q138xRead3Ok,q138xRead4Ok⟩,⟨q138xRead5Ok,q138xRead6Ok⟩,⟨q138xRead7Ok,q138xRead8Ok⟩,⟨⟨q138xRead9Ok,⟨q138xRead10Ok,q138xRead11Ok⟩⟩,⟨q138xRead12Ok,⟨q138xRead13Ok,q138xRead14Ok⟩⟩⟩,⟨q138xRead15Ok,q138xRead16Ok⟩,⟨q138xRead17Ok,q138xRead18Ok⟩⟩,⟨⟨q138xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q138xRead20Ok,⟨q138xRead21Ok,q138xRead22Ok⟩⟩,⟨q138xRead10Ok,q138xRead14Ok⟩,⟨⟨q138xRead9Ok,⟨q138xRead10Ok,q138xRead11Ok⟩⟩,⟨q138xRead12Ok,⟨q138xRead13Ok,q138xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q138xRead23Ok,q138xRead24Ok⟩,⟨q138xRead25Ok,q138xRead26Ok⟩,q138xRead27Ok,q138xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q138xRead29Ok,q138xRead30Ok⟩,⟨q138xRead10Ok,q138xRead14Ok⟩,⟨⟨q138xRead9Ok,⟨q138xRead10Ok,q138xRead11Ok⟩⟩,⟨q138xRead12Ok,⟨q138xRead13Ok,q138xRead14Ok⟩⟩⟩,⟨q138xRead31Ok,q138xRead32Ok⟩⟩)⟩
def q138xPay : BasicRead := ⟨⟨q138xRead3,q138xRead33⟩,⟨q138xRead34,q138xRead35⟩,(.left ⟨0x0400009e55f76b950000000000000000040000b53350bbe4,0x040000c2b18f9faf0000000000000000040000e475a31553⟩ ⟨⟨0x040000e9c318f5430000000000000000040000e5008d07fd,0x040000f3eb57297e0000000000000000040000e9bbe4db38⟩,⟨0x040000c29a14fdd10000000000000000040000c9c6c2897a,0x040000d7c615dbbf0000000000000000040000d90cd58ba4⟩⟩ ⟨⟨0x040000f074237f810000000000000000040000ead4921c94,0x040001072c2e16020000000000000000040000f7995380df⟩,⟨0x040000b65f8002fb0000000000000000040000c0b67d6256,0x040000d441064a0f0000000000000000040000d5e49fd9a6⟩⟩ ⟨⟨0x040000fddf11bd3e0000000000000000040000f6d6cb2f92,0x040001226fdfa8ee00000000000000000400010d2f518d10⟩,⟨0x040000a639666ee90000000000000000040000b340fef6ae,0x040000cd4170a6450000000000000000040000cf6fe7a97f⟩⟩),⟨0x040004aa6e6368f40000000000000000040004e86836ff82,0x040004aa6e6368f50000000000000000040004e86836ff83⟩,⟨0x040006855463e7ec000000000000000004000567ec429344,0x040006855463e7ed000000000000000004000567ec429345⟩⟩
theorem q138xPayValid : q138xPay.Valid 2 := ⟨⟨q138xRead3Ok,q138xRead33Ok⟩,⟨q138xRead34Ok,q138xRead35Ok⟩⟩
theorem q138xCheck : q138xLeaf.basic 2 p12 .small q138xInput q138xPay = true := by decide +kernel
theorem q138xDone  : Solved p12 .small 80 2 q138xInput := q138xLeafValid.basic q138xPayValid q138xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
