import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q90xRead1 : Source := (Grid.page0.discount.pull 2 0x3c120)
private theorem q90xRead1Ok : q90xRead1.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3c120)
private def q90xRead2 : Source := ((Grid.page0.discount.slice 384 1).append 1 (Grid.page512.discount.slice 64 1))
private theorem q90xRead2Ok : q90xRead2.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel)))
private def q90xRead3 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q90xRead3Ok : q90xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q90xRead4 : Source := (Grid.page0.discount.pull 2 0x201)
private theorem q90xRead4Ok : q90xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x201)
private def q90xRead5 : Source := (Grid.page0.discount.pull 2 0x21c60)
private theorem q90xRead5Ok : q90xRead5.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x21c60)
private def q90xRead6 : Source := (Grid.page0.discount.pull 2 0x21e61)
private theorem q90xRead6Ok : q90xRead6.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x21e61)
private def q90xRead7 : Source := (Grid.page0.discount.pull 2 0x33ce4)
private theorem q90xRead7Ok : q90xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x33ce4)
private def q90xRead8 : Source := ((Grid.page0.discount.slice 339 1).append 1 (Grid.page512.discount.slice 19 1))
private theorem q90xRead8Ok : q90xRead8.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=339) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=19) (m:=1) (by decide +kernel)))
private def q90xRead9 : Source := (Grid.aux0.phi.pull 2 0x582c)
private theorem q90xRead9Ok : q90xRead9.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x582c (by decide +kernel))
private def q90xRead10 : Source := (Grid.aux0.dphi.pull 2 0x582c)
private theorem q90xRead10Ok : q90xRead10.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x582c (by decide +kernel))
private def q90xRead11 : Source := (Grid.aux0.dphi.pull 2 0x5a2d)
private theorem q90xRead11Ok : q90xRead11.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x5a2d (by decide +kernel))
private def q90xRead12 : Source := (Grid.aux0.phi.pull 2 0x823b)
private theorem q90xRead12Ok : q90xRead12.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x823b (by decide +kernel))
private def q90xRead13 : Source := (Grid.aux0.dphi.pull 2 0x823b)
private theorem q90xRead13Ok : q90xRead13.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x823b (by decide +kernel))
private def q90xRead14 : Source := (Grid.aux0.dphi.pull 2 0x843c)
private theorem q90xRead14Ok : q90xRead14.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x843c (by decide +kernel))
private def q90xRead15 : Source := (Grid.aux0.sinc.pull 2 0x582c)
private theorem q90xRead15Ok : q90xRead15.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x582c (by decide +kernel))
private def q90xRead16 : Source := (Grid.aux0.sinc.pull 2 0x843c)
private theorem q90xRead16Ok : q90xRead16.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x843c (by decide +kernel))
private def q90xRead17 : Source := (Grid.aux0.th.pull 2 0x582c)
private theorem q90xRead17Ok : q90xRead17.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x582c (by decide +kernel))
private def q90xRead18 : Source := (Grid.aux0.th.pull 2 0x843c)
private theorem q90xRead18Ok : q90xRead18.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x843c (by decide +kernel))
private def q90xRead19 : Source := ((Grid.page0.discount.slice 336 1).append 1 (Grid.page512.discount.slice 16 1))
private theorem q90xRead19Ok : q90xRead19.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=336) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=16) (m:=1) (by decide +kernel)))
private def q90xRead20 : Source := (Grid.aux0.phi.pull 2 0x6c33)
private theorem q90xRead20Ok : q90xRead20.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x6c33 (by decide +kernel))
private def q90xRead21 : Source := (Grid.aux0.dphi.pull 2 0x6c33)
private theorem q90xRead21Ok : q90xRead21.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x6c33 (by decide +kernel))
private def q90xRead22 : Source := (Grid.aux0.dphi.pull 2 0x6e34)
private theorem q90xRead22Ok : q90xRead22.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x6e34 (by decide +kernel))
private def q90xRead23 : Source := (Grid.page0.price.pull 2 0x3c120)
private theorem q90xRead23Ok : q90xRead23.Valid 2 Sample.U :=
  (Grid.verified0.2.pullFull 2 0x3c120)
private def q90xRead24 : Source := ((Grid.page0.price.slice 385 1).append 1 (Grid.page512.price.slice 65 1))
private theorem q90xRead24Ok : q90xRead24.Valid 2 Sample.U :=
  ((Grid.verified0.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=65) (m:=1) (by decide +kernel)))
private def q90xRead25 : Source := ((Grid.page0.price.slice 336 1).append 1 (Grid.page512.price.slice 16 1))
private theorem q90xRead25Ok : q90xRead25.Valid 2 Sample.U :=
  ((Grid.verified0.2.slice (i:=336) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=16) (m:=1) (by decide +kernel)))
private def q90xRead26 : Source := ((Grid.page0.price.slice 337 1).append 1 (Grid.page512.price.slice 17 1))
private theorem q90xRead26Ok : q90xRead26.Valid 2 Sample.U :=
  ((Grid.verified0.2.slice (i:=337) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=17) (m:=1) (by decide +kernel)))
private def q90xRead27 : Source := (Grid.page0.discount.pull 2 0xc03)
private theorem q90xRead27Ok : q90xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xc03)
private def q90xRead28 : Source := (Grid.page0.discount.pull 2 0x802)
private theorem q90xRead28Ok : q90xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x802)
private def q90xRead29 : Source := (Grid.page0.discount.pull 2 0x582c)
private theorem q90xRead29Ok : q90xRead29.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x582c)
private def q90xRead30 : Source := (Grid.page0.discount.pull 2 0x823b)
private theorem q90xRead30Ok : q90xRead30.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x823b)
private def q90xRead31 : Source := (Grid.page0.discount.pull 2 0x7636)
private theorem q90xRead31Ok : q90xRead31.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x7636)
private def q90xRead32 : Source := (Grid.page0.discount.pull 2 0x5e2d)
private theorem q90xRead32Ok : q90xRead32.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x5e2d)
private def q90xRead33 : Source := (Grid.page0.discount.pull 2 0x8e3f)
private theorem q90xRead33Ok : q90xRead33.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x8e3f)
private def q90xRead34 : Source := (Grid.page0.discount.pull 2 0x6c33)
private theorem q90xRead34Ok : q90xRead34.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x6c33)
def q90xInput : Cubes := ⟨⟨⟨0x0400001e0000000000000000000000000400001200000000,true⟩,⟨0x040000240000000000000000000000000400001800000000,true⟩⟩,⟨⟨0x04000011a9fbe76c000000000000000004000011a9fbe76c,true⟩,⟨0x04000015c28f5c29000000000000000004000015c28f5c29,true⟩⟩,⟨⟨0x040000280000000000000000000000000400002800000000,true⟩,⟨0x040000300000000000000000000000000400002c00000000,true⟩⟩,⟨⟨0x040000200000000000000000000000000400001000000000,true⟩,⟨0x040000400000000000000000000000000400002000000000,true⟩⟩⟩
def q90xLeaf : LeafData := ⟨⟨⟨q90xRead1,q90xRead2⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q90xRead3,q90xRead4⟩⟩,⟨⟨0x04000010e000000000000000000000000400000600000000,true⟩,⟨q90xRead5,q90xRead6⟩⟩,⟨0x04000bc3c3c3c3be000000000000000004000bc3c3c3c3be,0x04000e7e2519f907000000000000000004000e7e2519f907⟩,⟨q90xRead7,q90xRead8⟩,⟨⟨q90xRead9,⟨q90xRead10,q90xRead11⟩⟩,⟨q90xRead12,⟨q90xRead13,q90xRead14⟩⟩⟩,⟨q90xRead15,q90xRead16⟩,⟨q90xRead17,q90xRead18⟩,⟨⟨0x0400045f5577c1a100000000000000000400068a4999eea0,0x0400057483bcdd9800000000000000000400097c45bd8ea6⟩,⟨0x0400062e0d7635e800000000000000000400060bd00c47e9,0x040007b7569de15f00000000000000000400078bfc21bb3e⟩,⟨0x04000555555555550000000000000000040005d1745d1745,0x040006666666666700000000000000000400066666666667⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400004e621fa1f300000000000000000400004b0bd9c41b,true⟩⟩⟩,⟨⟨q90xRead19,(some ⟨⟨q90xRead20,⟨q90xRead21,q90xRead22⟩⟩,⟨q90xRead10,q90xRead14⟩,⟨⟨q90xRead9,⟨q90xRead10,q90xRead11⟩⟩,⟨q90xRead12,⟨q90xRead13,q90xRead14⟩⟩⟩⟩)⟩,⟨⟨q90xRead23,q90xRead24⟩,⟨q90xRead25,q90xRead26⟩,q90xRead27,q90xRead28,⟨0x0400079f71858be1000000000000000004000b2caa96434f,0x0400090b08653cfe000000000000000004000eba6389c6be⟩,⟨0x040000bfbda0acc80000000000000000040000bf2b3c1eba,0x040000bfbda28eab0000000000000000040000bf2b3dfdbe⟩,⟨0x040000c01f6e32140000000000000000040000bf6c03d4a4,0x040000c01f7015e20000000000000000040000bf6c05b4ed⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000fbfbe7bf1c0000000000000000040000fc5058a00e,0x040000fd44f9f1ff0000000000000000040000fd44f9f1ff,0x040000fca800286d0000000000000000040000fcce6c9daa,0x040000fca800286e0000000000000000040000fcce6c9dab⟩,⟨0x040000286699df18000000000000000004000026d4d1f8f4,0x0400002934643dd20000000000000000040000279c15c57d,0x04000028cd15e9a2000000000000000004000027380c3708,0x04000028cd15e9a3000000000000000004000027380c3709⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000db68ef271a0000000000000000040000dca69043c2,0x040000e166b8530a0000000000000000040000e01d9d32d7,0x040000de65f886240000000000000000040000de635152b7,0x040000de65f886250000000000000000040000de635152b8⟩⟩,⟨0x040000bfbda0acc80000000000000000040000bf2b3c1eba,0x040000c01f7015e20000000000000000040000bf6c05b4ed,0x040000bfec8c12870000000000000000040000bf497b7324,0x040000bfec8c12880000000000000000040000bf497b7325⟩,⟨0x040005ff15e5157800000000000000000400063df393418d,0x0400075dc96e80430000000000000000040007076e2d0ed3,0x0400069e60fda5de00000000000000000400069dc70a3417,0x0400069e60fda5df00000000000000000400069dc70a3418⟩,⟨⟨0x04000bc3c3c3c3be000000000000000004000bc3c3c3c3be,0x04000e7e2519f907000000000000000004000e7e2519f907,0x04000cfcace21471000000000000000004000cfcace21471,0x04000cfcace21472000000000000000004000cfcace21472⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,0x040005ff15e5157800000000000000000400063df393418d,0x0400075dc96e80430000000000000000040007076e2d0ed3⟩⟩,none⟩
theorem q90xLeafValid : q90xLeaf.Valid 2 := ⟨⟨⟨q90xRead1Ok,q90xRead2Ok⟩,⟨q90xRead3Ok,q90xRead4Ok⟩,⟨q90xRead5Ok,q90xRead6Ok⟩,⟨q90xRead7Ok,q90xRead8Ok⟩,⟨⟨q90xRead9Ok,⟨q90xRead10Ok,q90xRead11Ok⟩⟩,⟨q90xRead12Ok,⟨q90xRead13Ok,q90xRead14Ok⟩⟩⟩,⟨q90xRead15Ok,q90xRead16Ok⟩,⟨q90xRead17Ok,q90xRead18Ok⟩⟩,⟨⟨q90xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q90xRead20Ok,⟨q90xRead21Ok,q90xRead22Ok⟩⟩,⟨q90xRead10Ok,q90xRead14Ok⟩,⟨⟨q90xRead9Ok,⟨q90xRead10Ok,q90xRead11Ok⟩⟩,⟨q90xRead12Ok,⟨q90xRead13Ok,q90xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q90xRead23Ok,q90xRead24Ok⟩,⟨q90xRead25Ok,q90xRead26Ok⟩,q90xRead27Ok,q90xRead28Ok⟩⟩,(by intro t ht; cases ht)⟩
def q90xPay : RefinedRead := ⟨⟨q90xRead29,q90xRead30⟩,⟨q90xRead31,⟨q90xRead32,q90xRead33⟩,⟨q90xRead32,q90xRead33⟩⟩,⟨q90xRead34,⟨q90xRead29,q90xRead30⟩,⟨q90xRead29,q90xRead30⟩⟩,(.right ⟨⟨0x040000fc57c377460000000000000000040000fb1b4dff55,0x04000107bf14d344000000000000000004000106b0c8e9db,0x04000101f7bc51ec000000000000000004000100d178c46b,0x04000101f7bc51ed000000000000000004000100d178c46c⟩,⟨0x040000ec4a9aa0810000000000000000040000ed68d506ba,0x040000ef97be711d0000000000000000040000ef43a1d086,0x040000edee3e13c00000000000000000040000ee554ef420,0x040000edee3e13c10000000000000000040000ee554ef421⟩⟩),⟨⟨0x04003f3f152728c50000000000000000040044f347ed917c,0x04005d41286c1459000000000000000004005d41286c1459,0x04004c0fd8d4a24e000000000000000004004fa8f1acbb50,0x04004c0fd8d4a24f000000000000000004004fa8f1acbb51⟩,⟨0x0400011fd41af40c000000000000000004000112a5dd4f46,0x04000126a779440500000000000000000400011929370a4b,0x0400012338ab987b000000000000000004000115e2a7ac87,0x0400012338ab987c000000000000000004000115e2a7ac88⟩⟩⟩
theorem q90xPayValid : q90xPay.Valid 2 := ⟨⟨q90xRead29Ok,q90xRead30Ok⟩,⟨q90xRead31Ok,⟨q90xRead32Ok,q90xRead33Ok⟩,⟨q90xRead32Ok,q90xRead33Ok⟩⟩,⟨q90xRead34Ok,⟨q90xRead29Ok,q90xRead30Ok⟩,⟨q90xRead29Ok,q90xRead30Ok⟩⟩,True.intro⟩
theorem q90xCheck : Mixed.LeafData.refined q90xLeaf 2 pMidSeven .small q90xInput q90xPay = true := by decide +kernel
theorem q90xDone  : Solved pMidSeven .small 1 2 q90xInput := Mixed.refined q90xLeafValid q90xPayValid q90xCheck
end FreeOrder.FullInfo.Packed.GenSevenSmall
