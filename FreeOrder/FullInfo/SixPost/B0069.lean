import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q69xRead1 : Source := ((Grid.page15872.discount.slice 256 1).append 1 (Grid.page18432.discount.slice 0 1))
private theorem q69xRead1Ok : q69xRead1.Valid 2 Sample.v :=
  ((Grid.verified15872.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q69xRead2 : Source := ((Grid.page16896.discount.slice 0 1).append 1 (Grid.page19968.discount.slice 0 1))
private theorem q69xRead2Ok : q69xRead2.Valid 2 Sample.v :=
  ((Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified19968.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q69xRead3 : Source := (Grid.page0.discount.pull 2 0xe673)
private theorem q69xRead3Ok : q69xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xe673)
private def q69xRead4 : Source := (Grid.page0.discount.pull 2 0xe874)
private theorem q69xRead4Ok : q69xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xe874)
private def q69xRead5 : Source := (Grid.page5120.discount.pull 2 0x2bf58)
private theorem q69xRead5Ok : q69xRead5.Valid 2 Sample.v :=
  (Grid.verified5120.1.pullFull 2 0x2bf58)
private def q69xRead6 : Source := (Grid.page5120.discount.pull 2 0x2c159)
private theorem q69xRead6Ok : q69xRead6.Valid 2 Sample.v :=
  (Grid.verified5120.1.pullFull 2 0x2c159)
private def q69xRead7 : Source := ((Grid.page14848.discount.slice 169 1).append 1 (Grid.page16896.discount.slice 425 1))
private theorem q69xRead7Ok : q69xRead7.Valid 2 Sample.v :=
  ((Grid.verified14848.1.slice (i:=169) (m:=1) (by decide +kernel)).append (Grid.verified16896.1.slice (i:=425) (m:=1) (by decide +kernel)))
private def q69xRead8 : Source := ((Grid.page15872.discount.slice 468 1).append 1 (Grid.page18944.discount.slice 468 1))
private theorem q69xRead8Ok : q69xRead8.Valid 2 Sample.v :=
  ((Grid.verified15872.1.slice (i:=468) (m:=1) (by decide +kernel)).append (Grid.verified18944.1.slice (i:=468) (m:=1) (by decide +kernel)))
private def q69xRead9 : Source := (Grid.aux512.phi.pull 2 0x562b)
private theorem q69xRead9Ok : q69xRead9.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x562b (by decide +kernel))
private def q69xRead10 : Source := (Grid.aux512.dphi.pull 2 0x562b)
private theorem q69xRead10Ok : q69xRead10.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x562b (by decide +kernel))
private def q69xRead11 : Source := (Grid.aux512.dphi.pull 2 0x582c)
private theorem q69xRead11Ok : q69xRead11.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x582c (by decide +kernel))
private def q69xRead12 : Source := (Grid.aux1024.phi.pull 2 0xac56)
private theorem q69xRead12Ok : q69xRead12.Valid 2 Sample.phi :=
  (Grid.certified1024.phi.short 2 0xac56 (by decide +kernel))
private def q69xRead13 : Source := (Grid.aux1024.dphi.pull 2 0xac56)
private theorem q69xRead13Ok : q69xRead13.Valid 2 Sample.dphi :=
  (Grid.certified1024.dphi.short 2 0xac56 (by decide +kernel))
private def q69xRead14 : Source := (Grid.aux1024.dphi.pull 2 0xae57)
private theorem q69xRead14Ok : q69xRead14.Valid 2 Sample.dphi :=
  (Grid.certified1024.dphi.short 2 0xae57 (by decide +kernel))
private def q69xRead15 : Source := (Grid.aux512.sinc.pull 2 0x562b)
private theorem q69xRead15Ok : q69xRead15.Valid 2 Sample.sinc :=
  (Grid.certified512.sinc.short 2 0x562b (by decide +kernel))
private def q69xRead16 : Source := (Grid.aux1024.sinc.pull 2 0xae57)
private theorem q69xRead16Ok : q69xRead16.Valid 2 Sample.sinc :=
  (Grid.certified1024.sinc.short 2 0xae57 (by decide +kernel))
private def q69xRead17 : Source := (Grid.aux512.th.pull 2 0x562b)
private theorem q69xRead17Ok : q69xRead17.Valid 2 Sample.th :=
  (Grid.certified512.th.short 2 0x562b (by decide +kernel))
private def q69xRead18 : Source := (Grid.aux1024.th.pull 2 0xae57)
private theorem q69xRead18Ok : q69xRead18.Valid 2 Sample.th :=
  (Grid.certified1024.th.short 2 0xae57 (by decide +kernel))
private def q69xRead19 : Source := ((Grid.page16384.discount.slice 128 1).append 1 (Grid.page18944.discount.slice 256 1))
private theorem q69xRead19Ok : q69xRead19.Valid 2 Sample.v :=
  ((Grid.verified16384.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified18944.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q69xRead20 : Source := ((Grid.page15872.price.slice 256 1).append 1 (Grid.page18432.price.slice 0 1))
private theorem q69xRead20Ok : q69xRead20.Valid 2 Sample.U :=
  ((Grid.verified15872.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified18432.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q69xRead21 : Source := ((Grid.page16896.price.slice 1 1).append 1 (Grid.page19968.price.slice 1 1))
private theorem q69xRead21Ok : q69xRead21.Valid 2 Sample.U :=
  ((Grid.verified16896.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified19968.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q69xRead22 : Source := ((Grid.page16384.price.slice 128 1).append 1 (Grid.page18944.price.slice 256 1))
private theorem q69xRead22Ok : q69xRead22.Valid 2 Sample.U :=
  ((Grid.verified16384.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified18944.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q69xRead23 : Source := ((Grid.page16384.price.slice 129 1).append 1 (Grid.page18944.price.slice 257 1))
private theorem q69xRead23Ok : q69xRead23.Valid 2 Sample.U :=
  ((Grid.verified16384.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified18944.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q69xRead24 : Source := (Grid.page512.discount.pull 2 0x38961)
private theorem q69xRead24Ok : q69xRead24.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x38961)
private def q69xRead25 : Source := (Grid.page0.discount.pull 2 0x1e2ef)
private theorem q69xRead25Ok : q69xRead25.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1e2ef)
private def q69xRead26 : Source := (Grid.page512.discount.pull 2 0x562b)
private theorem q69xRead26Ok : q69xRead26.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x562b)
private def q69xRead27 : Source := (Grid.page1024.discount.pull 2 0xac56)
private theorem q69xRead27Ok : q69xRead27.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0xac56)
private def q69xRead28 : Source := (Grid.page1024.discount.pull 2 0xb830)
private theorem q69xRead28Ok : q69xRead28.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0xb830)
private def q69xRead29 : Source := ((Grid.page1536.discount.slice 490 1).append 1 (Grid.page2048.discount.slice 78 1))
private theorem q69xRead29Ok : q69xRead29.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=490) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=78) (m:=1) (by decide +kernel)))
def q69xInput : Cubes := ⟨⟨⟨0x04000480000000000000000000000000040003f000000000,true⟩,⟨0x040004e00000000000000000000000000400042000000000,true⟩⟩,⟨⟨0x0400000e147ae14700000000000000000400000e147ae147,true⟩,⟨0x04000011a9fbe76d000000000000000004000011a9fbe76d,true⟩⟩,⟨⟨0x04000276f8000000000000000000000004000276f8000000,true⟩,⟨0x040003edf00000000000000000000000040003edf0000000,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040018000000000000000000000000000400180000000000,true⟩⟩⟩
def q69xLeaf : LeafData := ⟨⟨⟨q69xRead1,q69xRead2⟩,⟨⟨0x040000073000000000000000000000000400000730000000,true⟩,⟨q69xRead3,q69xRead4⟩⟩,⟨⟨0x04000155f000000000000000000000000400015580000000,true⟩,⟨q69xRead5,q69xRead6⟩⟩,⟨0x04000e7e2519f834000000000000000004000e7e2519f834,0x0400122e8ba2e99b00000000000000000400122e8ba2e99b⟩,⟨q69xRead7,q69xRead8⟩,⟨⟨q69xRead9,⟨q69xRead10,q69xRead11⟩⟩,⟨q69xRead12,⟨q69xRead13,q69xRead14⟩⟩⟩,⟨q69xRead15,q69xRead16⟩,⟨q69xRead17,q69xRead18⟩,⟨⟨0x040001000502b507000000000000000004000100167639af,0x040001000de9c0950000000000000000040001002adfd0fc⟩,⟨0x0400073e31bdbb3f00000000000000000400072a1b3f7b2e,0x040009239ab2e65200000000000000000400090ceade5c17⟩,⟨0x04000041263072c6000000000000000004000041263072c6,0x04000067dd9d6226000000000000000004000067dd9d6226⟩,⟨0x040000f8e30919220000000000000000040000f8f11bf6fe,true⟩,⟨0x040001668ead77ff0000000000000000040001668ead77ff,true⟩⟩⟩,⟨⟨q69xRead19,none⟩,⟨⟨q69xRead20,q69xRead21⟩,⟨q69xRead22,q69xRead23⟩,q69xRead24,q69xRead25,⟨0x04000101f8392b1c00000000000000000400010434b1a2fb,0x04000102e037c75c0000000000000000040001051727f9d8⟩,⟨0x0400027be2887ae3000000000000000004000248cd4d5419,0x0400027be29d2ecc000000000000000004000248cd5ed6b1⟩,⟨0x040002969ea60d7d00000000000000000400025b4eebdad5,0x040002969ebc886d00000000000000000400025b4efe7da0⟩⟩,⟨⟨0x04000041263072c6000000000000000004000041263072c6,0x04000067dd9d6226000000000000000004000067dd9d6226,0x0400005012b05ca900000000000000000400005012b05ca9,0x0400005012b05caa00000000000000000400005012b05caa⟩,⟨0x040000c96536143a0000000000000000040000c96536143a,0x040000e1708289780000000000000000040000e170828978,0x040000d5a680f8c60000000000000000040000d5a680f8c6,0x040000d5a680f8c70000000000000000040000d5a680f8c7⟩,⟨0x040000f000bb061c0000000000000000040000e5306b538e,0x040000f4c944c8e90000000000000000040000e95e2613f9,0x040000f2983d05350000000000000000040000e75b839f97,0x040000f2983d05360000000000000000040000e75b839f98⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000f54ade0fe60000000000000000040000edc8717765,0x040000fb457f8b350000000000000000040000f6312bba35,0x040000f8ad8ad9030000000000000000040000f240441bb3,0x040000f8ad8ad9040000000000000000040000f240441bb4⟩⟩,⟨0x0400027be2887ae3000000000000000004000248cd4d5419,0x040002969ebc886d00000000000000000400025b4efe7da0,0x04000289f6520da20000000000000000040002523cba6c91,0x04000289f6520da30000000000000000040002523cba6c92⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x04000e7e2519f834000000000000000004000e7e2519f834,0x0400122e8ba2e99b00000000000000000400122e8ba2e99b,0x04001021084210a1000000000000000004001021084210a1,0x04001021084210a2000000000000000004001021084210a2⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,none⟩
theorem q69xLeafValid : q69xLeaf.Valid 2 := ⟨⟨⟨q69xRead1Ok,q69xRead2Ok⟩,⟨q69xRead3Ok,q69xRead4Ok⟩,⟨q69xRead5Ok,q69xRead6Ok⟩,⟨q69xRead7Ok,q69xRead8Ok⟩,⟨⟨q69xRead9Ok,⟨q69xRead10Ok,q69xRead11Ok⟩⟩,⟨q69xRead12Ok,⟨q69xRead13Ok,q69xRead14Ok⟩⟩⟩,⟨q69xRead15Ok,q69xRead16Ok⟩,⟨q69xRead17Ok,q69xRead18Ok⟩⟩,⟨⟨q69xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q69xRead20Ok,q69xRead21Ok⟩,⟨q69xRead22Ok,q69xRead23Ok⟩,q69xRead24Ok,q69xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q69xPay : BasicRead := ⟨⟨q69xRead26,q69xRead27⟩,⟨q69xRead28,q69xRead29⟩,(.right ⟨0x04000f5272c82805000000000000000004000a020237bf02,0x040017d0406c6213000000000000000004000c87ba7faf4e⟩ ⟨⟨0x0400027be2887ae3000000000000000004000248cd4d5419,0x040002969ebc886d00000000000000000400025b4efe7da0⟩,⟨0x0400000dd05f871a000000000000000004000011f4997bc7,0x0400002eec745bbe000000000000000004000029a12a2af3⟩⟩),⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩
theorem q69xPayValid : q69xPay.Valid 2 := ⟨⟨q69xRead26Ok,q69xRead27Ok⟩,⟨q69xRead28Ok,q69xRead29Ok⟩⟩
theorem q69xCheck : Mixed.ExactPayment.basic q69xLeaf 2 pMidSix .post q69xInput q69xPay = true := by decide +kernel
theorem q69xDone  : Solved pMidSix .post 1 2 q69xInput := Mixed.ExactPayment.basic_sound q69xLeafValid q69xPayValid q69xCheck
end FreeOrder.FullInfo.Packed.GenSixPost
