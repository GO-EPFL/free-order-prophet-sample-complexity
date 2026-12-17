import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidNineSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q53xRead1 : Source := (Grid.page6144.discount.pull 2 0x300c0)
private theorem q53xRead1Ok : q53xRead1.Valid 2 Sample.v :=
  (Grid.verified6144.1.pullFull 2 0x300c0)
private def q53xRead2 : Source := ((Grid.page6144.discount.slice 384 1).append 1 (Grid.page6656.discount.slice 64 1))
private theorem q53xRead2Ok : q53xRead2.Valid 2 Sample.v :=
  ((Grid.verified6144.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=64) (m:=1) (by decide +kernel)))
private def q53xRead3 : Source := (Grid.page0.discount.pull 2 0x11280)
private theorem q53xRead3Ok : q53xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x11280)
private def q53xRead4 : Source := (Grid.page0.discount.pull 2 0x11481)
private theorem q53xRead4Ok : q53xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x11481)
private def q53xRead5 : Source := (Grid.page3072.discount.pull 2 0x3537c)
private theorem q53xRead5Ok : q53xRead5.Valid 2 Sample.v :=
  (Grid.verified3072.1.pullFull 2 0x3537c)
private def q53xRead6 : Source := (Grid.page3072.discount.pull 2 0x3557d)
private theorem q53xRead6Ok : q53xRead6.Valid 2 Sample.v :=
  (Grid.verified3072.1.pullFull 2 0x3557d)
private def q53xRead7 : Source := (Grid.page5632.discount.pull 2 0x28482)
private theorem q53xRead7Ok : q53xRead7.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x28482)
private def q53xRead8 : Source := ((Grid.page5632.discount.slice 483 1).append 1 (Grid.page6144.discount.slice 163 1))
private theorem q53xRead8Ok : q53xRead8.Valid 2 Sample.v :=
  ((Grid.verified5632.1.slice (i:=483) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=163) (m:=1) (by decide +kernel)))
private def q53xRead9 : Source := (Grid.aux256.phi.pull 2 0x1389c)
private theorem q53xRead9Ok : q53xRead9.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x1389c (by decide +kernel))
private def q53xRead10 : Source := (Grid.aux256.dphi.pull 2 0x1389c)
private theorem q53xRead10Ok : q53xRead10.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x1389c (by decide +kernel))
private def q53xRead11 : Source := (Grid.aux256.dphi.pull 2 0x13a9d)
private theorem q53xRead11Ok : q53xRead11.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x13a9d (by decide +kernel))
private def q53xRead12 : Source := (Grid.aux512.phi.pull 2 0x7a3d)
private theorem q53xRead12Ok : q53xRead12.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x7a3d (by decide +kernel))
private def q53xRead13 : Source := (Grid.aux512.dphi.pull 2 0x7a3d)
private theorem q53xRead13Ok : q53xRead13.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x7a3d (by decide +kernel))
private def q53xRead14 : Source := (Grid.aux512.dphi.pull 2 0x7c3e)
private theorem q53xRead14Ok : q53xRead14.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x7c3e (by decide +kernel))
private def q53xRead15 : Source := (Grid.aux256.sinc.pull 2 0x1389c)
private theorem q53xRead15Ok : q53xRead15.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0x1389c (by decide +kernel))
private def q53xRead16 : Source := (Grid.aux512.sinc.pull 2 0x7c3e)
private theorem q53xRead16Ok : q53xRead16.Valid 2 Sample.sinc :=
  (Grid.certified512.sinc.short 2 0x7c3e (by decide +kernel))
private def q53xRead17 : Source := (Grid.aux256.th.pull 2 0x1389c)
private theorem q53xRead17Ok : q53xRead17.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0x1389c (by decide +kernel))
private def q53xRead18 : Source := (Grid.aux512.th.pull 2 0x7c3e)
private theorem q53xRead18Ok : q53xRead18.Valid 2 Sample.th :=
  (Grid.certified512.th.short 2 0x7c3e (by decide +kernel))
private def q53xRead19 : Source := (Grid.page6144.discount.pull 2 0x3c120)
private theorem q53xRead19Ok : q53xRead19.Valid 2 Sample.v :=
  (Grid.verified6144.1.pullFull 2 0x3c120)
private def q53xRead20 : Source := (Grid.aux256.phi.pull 2 0x1d6eb)
private theorem q53xRead20Ok : q53xRead20.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x1d6eb (by decide +kernel))
private def q53xRead21 : Source := (Grid.aux256.dphi.pull 2 0x1d6eb)
private theorem q53xRead21Ok : q53xRead21.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x1d6eb (by decide +kernel))
private def q53xRead22 : Source := (Grid.aux256.dphi.pull 2 0x1d8ec)
private theorem q53xRead22Ok : q53xRead22.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x1d8ec (by decide +kernel))
private def q53xRead23 : Source := (Grid.page6144.price.pull 2 0x300c0)
private theorem q53xRead23Ok : q53xRead23.Valid 2 Sample.U :=
  (Grid.verified6144.2.pullFull 2 0x300c0)
private def q53xRead24 : Source := ((Grid.page6144.price.slice 385 1).append 1 (Grid.page6656.price.slice 65 1))
private theorem q53xRead24Ok : q53xRead24.Valid 2 Sample.U :=
  ((Grid.verified6144.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified6656.2.slice (i:=65) (m:=1) (by decide +kernel)))
private def q53xRead25 : Source := (Grid.page6144.price.pull 2 0x3c120)
private theorem q53xRead25Ok : q53xRead25.Valid 2 Sample.U :=
  (Grid.verified6144.2.pullFull 2 0x3c120)
private def q53xRead26 : Source := (Grid.page6144.price.pull 2 0x3c321)
private theorem q53xRead26Ok : q53xRead26.Valid 2 Sample.U :=
  (Grid.verified6144.2.pullFull 2 0x3c321)
private def q53xRead27 : Source := (Grid.page0.discount.pull 2 0xe279)
private theorem q53xRead27Ok : q53xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xe279)
private def q53xRead28 : Source := (Grid.page0.discount.pull 2 0x703a)
private theorem q53xRead28Ok : q53xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x703a)
private def q53xRead29 : Source := (Grid.aux256.psi.pull 2 0x1d6eb)
private theorem q53xRead29Ok : q53xRead29.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x1d6eb (by decide +kernel))
private def q53xRead30 : Source := (Grid.aux256.psi.pull 2 0x1d8ec)
private theorem q53xRead30Ok : q53xRead30.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x1d8ec (by decide +kernel))
private def q53xRead31 : Source := (Grid.aux256.psi.pull 2 0x1389c)
private theorem q53xRead31Ok : q53xRead31.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x1389c (by decide +kernel))
private def q53xRead32 : Source := (Grid.aux512.psi.pull 2 0x7c3e)
private theorem q53xRead32Ok : q53xRead32.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x7c3e (by decide +kernel))
private def q53xRead33 : Source := (Grid.page0.discount.pull 2 0x3399c)
private theorem q53xRead33Ok : q53xRead33.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3399c)
private def q53xRead34 : Source := (Grid.page512.discount.pull 2 0x7a3d)
private theorem q53xRead34Ok : q53xRead34.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x7a3d)
private def q53xRead35 : Source := (Grid.page512.discount.pull 2 0x7e47)
private theorem q53xRead35Ok : q53xRead35.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x7e47)
private def q53xRead36 : Source := (Grid.page0.discount.pull 2 0x3a9da)
private theorem q53xRead36Ok : q53xRead36.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3a9da)
private def q53xRead37 : Source := (Grid.page512.discount.pull 2 0x156b3)
private theorem q53xRead37Ok : q53xRead37.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x156b3)
private def q53xRead38 : Source := (Grid.page0.discount.pull 2 0x3d7eb)
private theorem q53xRead38Ok : q53xRead38.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3d7eb)
private def q53xRead39 : Source := (Grid.page5632.discount.pull 2 0x3e934)
private theorem q53xRead39Ok : q53xRead39.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x3e934)
def q53xInput : Cubes := ⟨⟨⟨0x040001980000000000000000000000000400018c00000000,true⟩,⟨0x040001a40000000000000000000000000400019800000000,true⟩⟩,⟨⟨0x0400001b22d0e56000000000000000000400001b22d0e560,true⟩,⟨0x04000023d70a3d71000000000000000004000023d70a3d71,true⟩⟩,⟨⟨0x040000f34adb6db60000000000000000040000f34adb6db6,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x0400002912ad740d00000000000000000400002d30f64c12,true⟩,⟨0x040000318d7ab03f00000000000000000400003595b0769d,true⟩⟩⟩
def q53xLeaf : LeafData := ⟨⟨⟨q53xRead1,q53xRead2⟩,⟨⟨0x040000089000000000000000000000000400000800000000,true⟩,⟨q53xRead3,q53xRead4⟩⟩,⟨⟨0x040000da900000000000000000000000040000d7c0000000,true⟩,⟨q53xRead5,q53xRead6⟩⟩,⟨0x040007249249247f0000000000000000040007249249247f,0x0400096f1826a45100000000000000000400096f1826a451⟩,⟨q53xRead7,q53xRead8⟩,⟨⟨q53xRead9,⟨q53xRead10,q53xRead11⟩⟩,⟨q53xRead12,⟨q53xRead13,q53xRead14⟩⟩⟩,⟨q53xRead15,q53xRead16⟩,⟨q53xRead17,q53xRead18⟩,⟨⟨0x0400010c55d528f700000000000000000400010d9cb4249f,0x0400010ec9cf1adf00000000000000000400011055a3b92a⟩,⟨0x040002ef7385f4270000000000000000040002e7a2e85593,0x040003f03ec50bf40000000000000000040003e65ef5e0c8⟩,⟨0x040001000000000000000000000000000400010000000000,0x0400010d5f0f6a2d00000000000000000400010d5f0f6a2d⟩,⟨0x040000f8f1f69b320000000000000000040000f9a7a79ce2,true⟩,⟨0x040000b4f16e1d5b0000000000000000040000b4f16e1d5b,true⟩⟩⟩,⟨⟨q53xRead19,(some ⟨⟨q53xRead20,⟨q53xRead21,q53xRead22⟩⟩,⟨q53xRead10,q53xRead14⟩,⟨⟨q53xRead9,⟨q53xRead10,q53xRead11⟩⟩,⟨q53xRead12,⟨q53xRead13,q53xRead14⟩⟩⟩⟩)⟩,⟨⟨q53xRead23,q53xRead24⟩,⟨q53xRead25,q53xRead26⟩,q53xRead27,q53xRead28,⟨0x0400013d8fef9693000000000000000004000141451b5537,0x04000141451b82130000000000000000040001453fe8e815⟩,⟨0x04000126c7ee124e000000000000000004000121acb5fc4f,0x04000126c7f28546000000000000000004000121acba4829⟩,⟨0x0400012bfa375ffc000000000000000004000126c7ee7442,0x0400012bfa3bfb77000000000000000004000126c7f2e73a⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000e08fb823ed0000000000000000040000e08fb823ed,0x040000e8923909b50000000000000000040000e8923909b5,0x040000e4950b5b5f0000000000000000040000e4950b5b5f,0x040000e4950b5b600000000000000000040000e4950b5b60⟩,⟨0x040000735e5ef08000000000000000000400007067be4c26,0x040000765883ff850000000000000000040000735e5f1335,0x04000074db0df02a000000000000000004000071e29134d8,0x04000074db0df02b000000000000000004000071e29134d9⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000d4c5ca62d70000000000000000040000d30fefc48c,0x040000d82c538e600000000000000000040000d69235c5e4,0x040000d67d5d242d0000000000000000040000d4d55fb264,0x040000d67d5d242e0000000000000000040000d4d55fb265⟩⟩,⟨0x04000126c7ee124e000000000000000004000121acb5fc4f,0x0400012bfa3bfb77000000000000000004000126c7f2e73a,0x040001295e3eb8e100000000000000000400012437668f8f,0x040001295e3eb8e200000000000000000400012437668f90⟩,⟨0x040004ec137d76080000000000000000040004b25f7ffc4e,0x0400056d85e7081900000000000000000400052de464c677,0x0400052ac9fa22580000000000000000040004ee36cc5f0c,0x0400052ac9fa22590000000000000000040004ee36cc5f0d⟩,⟨⟨0x040007249249247f0000000000000000040007249249247f,0x0400096f1826a45100000000000000000400096f1826a451,0x040008214d0214ed0000000000000000040008214d0214ed,0x040008214d0214ee0000000000000000040008214d0214ee⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,0x040004ec137d76080000000000000000040004b25f7ffc4e,0x0400056d85e7081900000000000000000400052de464c677⟩⟩,(some ⟨⟨⟨q53xRead29,q53xRead30⟩,⟨q53xRead10,q53xRead14⟩,⟨⟨q53xRead9,⟨q53xRead10,q53xRead11⟩⟩,⟨q53xRead12,⟨q53xRead13,q53xRead14⟩⟩⟩,⟨q53xRead31,q53xRead32⟩,⟨0x040000ee7f7c9a550000000000000000040000ee7f7c9a55,0x040000f3526c43670000000000000000040000f3526c4367⟩⟩,⟨0x0400011ef7fedf4c00000000000000000400011a00cfc9c7,0x04000126965e5f6c0000000000000000040001217c37b333,0x04000122ba68202000000000000000000400011db1f9e5d8,0x04000122ba68202100000000000000000400011db1f9e5d9⟩⟩)⟩
theorem q53xLeafValid : q53xLeaf.Valid 2 := ⟨⟨⟨q53xRead1Ok,q53xRead2Ok⟩,⟨q53xRead3Ok,q53xRead4Ok⟩,⟨q53xRead5Ok,q53xRead6Ok⟩,⟨q53xRead7Ok,q53xRead8Ok⟩,⟨⟨q53xRead9Ok,⟨q53xRead10Ok,q53xRead11Ok⟩⟩,⟨q53xRead12Ok,⟨q53xRead13Ok,q53xRead14Ok⟩⟩⟩,⟨q53xRead15Ok,q53xRead16Ok⟩,⟨q53xRead17Ok,q53xRead18Ok⟩⟩,⟨⟨q53xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q53xRead20Ok,⟨q53xRead21Ok,q53xRead22Ok⟩⟩,⟨q53xRead10Ok,q53xRead14Ok⟩,⟨⟨q53xRead9Ok,⟨q53xRead10Ok,q53xRead11Ok⟩⟩,⟨q53xRead12Ok,⟨q53xRead13Ok,q53xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q53xRead23Ok,q53xRead24Ok⟩,⟨q53xRead25Ok,q53xRead26Ok⟩,q53xRead27Ok,q53xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q53xRead29Ok,q53xRead30Ok⟩,⟨q53xRead10Ok,q53xRead14Ok⟩,⟨⟨q53xRead9Ok,⟨q53xRead10Ok,q53xRead11Ok⟩⟩,⟨q53xRead12Ok,⟨q53xRead13Ok,q53xRead14Ok⟩⟩⟩,⟨q53xRead31Ok,q53xRead32Ok⟩⟩)⟩
def q53xPay : RefinedRead := ⟨⟨q53xRead33,q53xRead34⟩,⟨q53xRead35,⟨q53xRead36,q53xRead37⟩,⟨q53xRead36,q53xRead37⟩⟩,⟨q53xRead38,⟨q53xRead33,q53xRead34⟩,⟨q53xRead33,q53xRead34⟩⟩,(.left ⟨q53xRead39,⟨q53xRead7,q53xRead8⟩,⟨q53xRead7,q53xRead8⟩⟩ ⟨0x040000d39e37dc520000000000000000040000dd28a33fb4,0x040000e5cc65a08b0000000000000000040000f0fb57ab69,0x040000dc43c81a9a0000000000000000040000e692b6c6b5,0x040000dc43c81a9b0000000000000000040000e692b6c6b6⟩ ⟨⟨0x040000d4b6dc29200000000000000000040000d755819396,0x040000dcfcd5f31c0000000000000000040000dfef4d359b,0x040000d8c5a581b10000000000000000040000db8cd93dde,0x040000d8c5a581b20000000000000000040000db8cd93ddf⟩,⟨0x040000dd2f223cac0000000000000000040000d7700d8772,0x040000e9e408c48f0000000000000000040000e579b88e17,0x040000e35c2b8ba80000000000000000040000de3c31979c,0x040000e35c2b8ba90000000000000000040000de3c31979d⟩⟩ ⟨⟨0x040000d94a16e92c0000000000000000040000dc5d48caa1,0x040000e45ffc8b0f0000000000000000040000e7cd37cdc7,0x040000deb1be293d0000000000000000040000e1f0389951,0x040000deb1be293e0000000000000000040000e1f0389952⟩,⟨0x040000d930766c8d0000000000000000040000d2d4e13d45,0x040000e83373295d0000000000000000040000e34eaff8d1,0x040000e071c5071d0000000000000000040000dac27af093,0x040000e071c5071e0000000000000000040000dac27af094⟩⟩ ⟨⟨0x040000eb0728ed730000000000000000040000ec47cec008,0x040000f64b4978250000000000000000040000f7b60bad08,0x040000f0877837bd0000000000000000040000f1dc5f1ef4,0x040000f0877837be0000000000000000040000f1dc5f1ef5⟩,⟨0x040000cfffa8b9d80000000000000000040000ca17c12ce9,0x040000dfeb3e36470000000000000000040000dae49e4941,0x040000d7aa56d19b0000000000000000040000d2285e8c7f,0x040000d7aa56d19c0000000000000000040000d2285e8c80⟩⟩),⟨⟨0x040007a78e99b0d00000000000000000040007a78e99b0d0,0x04000a6f6341068f000000000000000004000a6f6341068f,0x040008d8d4a5bf4b0000000000000000040008d8d4a5bf4b,0x040008d8d4a5bf4c0000000000000000040008d8d4a5bf4c⟩,⟨0x040004ec137d76080000000000000000040004b25f7ffc4e,0x040005288c6a06670000000000000000040004ec1380280e,0x04000509f53f626f0000000000000000040004cee2f30cff,0x04000509f53f62700000000000000000040004cee2f30d00⟩⟩⟩
theorem q53xPayValid : q53xPay.Valid 2 := ⟨⟨q53xRead33Ok,q53xRead34Ok⟩,⟨q53xRead35Ok,⟨q53xRead36Ok,q53xRead37Ok⟩,⟨q53xRead36Ok,q53xRead37Ok⟩⟩,⟨q53xRead38Ok,⟨q53xRead33Ok,q53xRead34Ok⟩,⟨q53xRead33Ok,q53xRead34Ok⟩⟩,⟨q53xRead39Ok,⟨q53xRead7Ok,q53xRead8Ok⟩,⟨q53xRead7Ok,q53xRead8Ok⟩⟩⟩
theorem q53xCheck : Mixed.LeafData.refined q53xLeaf 2 pMidNine .small q53xInput q53xPay = true := by decide +kernel
theorem q53xDone  : Solved pMidNine .small 1 2 q53xInput := Mixed.refined q53xLeafValid q53xPayValid q53xCheck
end FreeOrder.FullInfo.Packed.GenMidNineSmall
