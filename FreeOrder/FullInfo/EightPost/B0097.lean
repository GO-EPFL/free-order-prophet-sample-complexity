import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q97xRead1 : Source := ((Grid.page15360.discount.slice 0 1).append 1 (Grid.page18432.discount.slice 0 1))
private theorem q97xRead1Ok : q97xRead1.Valid 2 Sample.v :=
  ((Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q97xRead2 : Source := ((Grid.page16896.discount.slice 0 1).append 1 (Grid.page19968.discount.slice 0 1))
private theorem q97xRead2Ok : q97xRead2.Valid 2 Sample.v :=
  ((Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified19968.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q97xRead3 : Source := (Grid.page0.discount.slice 180 2)
private theorem q97xRead3Ok : q97xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=180) (m:=2) (by decide +kernel))
private def q97xRead4 : Source := (Grid.page0.discount.slice 181 2)
private theorem q97xRead4Ok : q97xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=181) (m:=2) (by decide +kernel))
private def q97xRead5 : Source := (Grid.page4096.discount.pull 2 0x3e3e9)
private theorem q97xRead5Ok : q97xRead5.Valid 2 Sample.v :=
  (Grid.verified4096.1.pullFull 2 0x3e3e9)
private def q97xRead6 : Source := (Grid.page4096.discount.pull 2 0x3e5ea)
private theorem q97xRead6Ok : q97xRead6.Valid 2 Sample.v :=
  (Grid.verified4096.1.pullFull 2 0x3e5ea)
private def q97xRead7 : Source := ((Grid.page13824.discount.slice 465 1).append 1 (Grid.page16384.discount.slice 341 1))
private theorem q97xRead7Ok : q97xRead7.Valid 2 Sample.v :=
  ((Grid.verified13824.1.slice (i:=465) (m:=1) (by decide +kernel)).append (Grid.verified16384.1.slice (i:=341) (m:=1) (by decide +kernel)))
private def q97xRead8 : Source := ((Grid.page15872.discount.slice 420 1).append 1 (Grid.page18944.discount.slice 165 1))
private theorem q97xRead8Ok : q97xRead8.Valid 2 Sample.v :=
  ((Grid.verified15872.1.slice (i:=420) (m:=1) (by decide +kernel)).append (Grid.verified18944.1.slice (i:=165) (m:=1) (by decide +kernel)))
private def q97xRead9 : Source := ((Grid.aux512.phi.slice 91 1).append 1 (Grid.aux768.phi.slice 90 1))
private theorem q97xRead9Ok : q97xRead9.Valid 2 Sample.phi :=
  ((Grid.certified512.phi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.slice (i:=90) (m:=1) (by decide +kernel)))
private def q97xRead10 : Source := ((Grid.aux512.dphi.slice 91 1).append 1 (Grid.aux768.dphi.slice 90 1))
private theorem q97xRead10Ok : q97xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=90) (m:=1) (by decide +kernel)))
private def q97xRead11 : Source := ((Grid.aux512.dphi.slice 92 1).append 1 (Grid.aux768.dphi.slice 91 1))
private theorem q97xRead11Ok : q97xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=92) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=91) (m:=1) (by decide +kernel)))
private def q97xRead12 : Source := ((Grid.aux1024.phi.slice 46 1).append 1 (Grid.aux1536.phi.slice 170 1))
private theorem q97xRead12Ok : q97xRead12.Valid 2 Sample.phi :=
  ((Grid.certified1024.phi.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.slice (i:=170) (m:=1) (by decide +kernel)))
private def q97xRead13 : Source := ((Grid.aux1024.dphi.slice 46 1).append 1 (Grid.aux1536.dphi.slice 170 1))
private theorem q97xRead13Ok : q97xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=170) (m:=1) (by decide +kernel)))
private def q97xRead14 : Source := ((Grid.aux1024.dphi.slice 47 1).append 1 (Grid.aux1536.dphi.slice 171 1))
private theorem q97xRead14Ok : q97xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=171) (m:=1) (by decide +kernel)))
private def q97xRead15 : Source := ((Grid.aux512.sinc.slice 91 1).append 1 (Grid.aux768.sinc.slice 90 1))
private theorem q97xRead15Ok : q97xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified512.sinc.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=90) (m:=1) (by decide +kernel)))
private def q97xRead16 : Source := ((Grid.aux1024.sinc.slice 47 1).append 1 (Grid.aux1536.sinc.slice 171 1))
private theorem q97xRead16Ok : q97xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified1024.sinc.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=171) (m:=1) (by decide +kernel)))
private def q97xRead17 : Source := ((Grid.aux512.th.slice 91 1).append 1 (Grid.aux768.th.slice 90 1))
private theorem q97xRead17Ok : q97xRead17.Valid 2 Sample.th :=
  ((Grid.certified512.th.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.th.slice (i:=90) (m:=1) (by decide +kernel)))
private def q97xRead18 : Source := ((Grid.aux1024.th.slice 47 1).append 1 (Grid.aux1536.th.slice 171 1))
private theorem q97xRead18Ok : q97xRead18.Valid 2 Sample.th :=
  ((Grid.certified1024.th.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.slice (i:=171) (m:=1) (by decide +kernel)))
private def q97xRead19 : Source := ((Grid.page15872.discount.slice 256 1).append 1 (Grid.page18944.discount.slice 256 1))
private theorem q97xRead19Ok : q97xRead19.Valid 2 Sample.v :=
  ((Grid.verified15872.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified18944.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q97xRead20 : Source := ((Grid.page15360.price.slice 0 1).append 1 (Grid.page18432.price.slice 0 1))
private theorem q97xRead20Ok : q97xRead20.Valid 2 Sample.U :=
  ((Grid.verified15360.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified18432.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q97xRead21 : Source := ((Grid.page16896.price.slice 1 1).append 1 (Grid.page19968.price.slice 1 1))
private theorem q97xRead21Ok : q97xRead21.Valid 2 Sample.U :=
  ((Grid.verified16896.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified19968.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q97xRead22 : Source := ((Grid.page15872.price.slice 256 1).append 1 (Grid.page18944.price.slice 256 1))
private theorem q97xRead22Ok : q97xRead22.Valid 2 Sample.U :=
  ((Grid.verified15872.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified18944.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q97xRead23 : Source := ((Grid.page15872.price.slice 257 1).append 1 (Grid.page18944.price.slice 257 1))
private theorem q97xRead23Ok : q97xRead23.Valid 2 Sample.U :=
  ((Grid.verified15872.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified18944.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q97xRead24 : Source := (Grid.page1024.discount.pull 2 0x38e0f)
private theorem q97xRead24Ok : q97xRead24.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x38e0f)
private def q97xRead25 : Source := (Grid.page0.discount.pull 2 0x2eb6f)
private theorem q97xRead25Ok : q97xRead25.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2eb6f)
private def q97xRead26 : Source := (Grid.page512.discount.pull 2 0x2b45b)
private theorem q97xRead26Ok : q97xRead26.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x2b45b)
private def q97xRead27 : Source := ((Grid.page1024.discount.slice 46 1).append 1 (Grid.page1536.discount.slice 170 1))
private theorem q97xRead27Ok : q97xRead27.Valid 2 Sample.v :=
  ((Grid.verified1024.1.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=170) (m:=1) (by decide +kernel)))
private def q97xRead28 : Source := ((Grid.page1024.discount.slice 355 1).append 1 (Grid.page1536.discount.slice 185 1))
private theorem q97xRead28Ok : q97xRead28.Valid 2 Sample.v :=
  ((Grid.verified1024.1.slice (i:=355) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=185) (m:=1) (by decide +kernel)))
private def q97xRead29 : Source := ((Grid.page2048.discount.slice 140 1).append 1 (Grid.page3072.discount.slice 192 1))
private theorem q97xRead29Ok : q97xRead29.Valid 2 Sample.v :=
  ((Grid.verified2048.1.slice (i:=140) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=192) (m:=1) (by decide +kernel)))
def q97xInput : Cubes := ⟨⟨⟨0x04000480000000000000000000000000040003c000000000,true⟩,⟨0x040004e00000000000000000000000000400042000000000,true⟩⟩,⟨⟨0x04000015c28f5c28000000000000000004000015c28f5c28,true⟩,⟨0x0400001b22d0e56100000000000000000400001b22d0e561,true⟩⟩,⟨⟨0x04000276f80000000000000000000000040001bb7c000000,true⟩,⟨0x040003edf0000000000000000000000004000276f8000000,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040018000000000000000000000000000400180000000000,true⟩⟩⟩
def q97xLeaf : LeafData := ⟨⟨⟨q97xRead1,q97xRead2⟩,⟨⟨0x0400000b5000000000000000000000000400000b40000000,true⟩,⟨q97xRead3,q97xRead4⟩⟩,⟨⟨0x0400011f1000000000000000000000000400011e90000000,true⟩,⟨q97xRead5,q97xRead6⟩⟩,⟨0x0400096f1826a3f700000000000000000400096f1826a3f7,0x04000bc3c3c3c449000000000000000004000bc3c3c3c449⟩,⟨q97xRead7,q97xRead8⟩,⟨⟨q97xRead9,⟨q97xRead10,q97xRead11⟩⟩,⟨q97xRead12,⟨q97xRead13,q97xRead14⟩⟩⟩,⟨q97xRead15,q97xRead16⟩,⟨q97xRead17,q97xRead18⟩,⟨⟨0x0400010005cf28f700000000000000000400010016fe4f08,0x04000100129c12d30000000000000000040001003d2de74e⟩,⟨0x040004bdd29a8a000000000000000000040004ad81d1680c,0x040005f4db44dad40000000000000000040005e6ad30f566⟩,⟨0x04000041263072c6000000000000000004000067dd9d6225,0x04000067dd9d6226000000000000000004000093c674a873⟩,⟨0x040000f4e9c672250000000000000000040000f4fe210de9,true⟩,⟨0x040001662d7b4fc800000000000000000400011bef131210,true⟩⟩⟩,⟨⟨q97xRead19,none⟩,⟨⟨q97xRead20,q97xRead21⟩,⟨q97xRead22,q97xRead23⟩,q97xRead24,q97xRead25,⟨0x04000101f8392b1c00000000000000000400010434b1a2fb,0x04000102e037c75c0000000000000000040001062a6105a1⟩,⟨0x0400027be2887ae3000000000000000004000234dfbf9431,0x0400027be29d2ecc000000000000000004000234dfcfea7d⟩,⟨0x040002969ea60d7d00000000000000000400025b4eebdad5,0x040002969ebc886d00000000000000000400025b4efe7da0⟩⟩,⟨⟨0x04000041263072c6000000000000000004000067dd9d6225,0x04000067dd9d6226000000000000000004000093c674a873,0x0400005012b05ca9000000000000000004000079fd4fe729,0x0400005012b05caa000000000000000004000079fd4fe72a⟩,⟨0x040000b4b976937d0000000000000000040000caf8b79794,0x040000d3a850450a0000000000000000040000df2465013c,0x040000c41ecaf03a0000000000000000040000d542a614dc,0x040000c41ecaf03b0000000000000000040000d542a614dd⟩,⟨0x040000f000bb061c0000000000000000040000e057f9d40f,0x040000f4c944c8e90000000000000000040000e95e2613f9,0x040000f2983d05350000000000000000040000e5306b6312,0x040000f2983d05360000000000000000040000e5306b6313⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000f54ade0fe60000000000000000040000f1f95b1fdc,0x040000fb457f8b350000000000000000040000f906e914c6,0x040000f8ad8ad9030000000000000000040000f5effd4a28,0x040000f8ad8ad9040000000000000000040000f5effd4a29⟩⟩,⟨0x0400027be2887ae3000000000000000004000234dfbf9431,0x040002969ebc886d00000000000000000400025b4efe7da0,0x04000289f6520da2000000000000000004000248cd56687e,0x04000289f6520da3000000000000000004000248cd56687f⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x0400096f1826a3f700000000000000000400096f1826a3f7,0x04000bc3c3c3c449000000000000000004000bc3c3c3c449,0x04000a78a0d67387000000000000000004000a78a0d67387,0x04000a78a0d67388000000000000000004000a78a0d67388⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,none⟩
theorem q97xLeafValid : q97xLeaf.Valid 2 := ⟨⟨⟨q97xRead1Ok,q97xRead2Ok⟩,⟨q97xRead3Ok,q97xRead4Ok⟩,⟨q97xRead5Ok,q97xRead6Ok⟩,⟨q97xRead7Ok,q97xRead8Ok⟩,⟨⟨q97xRead9Ok,⟨q97xRead10Ok,q97xRead11Ok⟩⟩,⟨q97xRead12Ok,⟨q97xRead13Ok,q97xRead14Ok⟩⟩⟩,⟨q97xRead15Ok,q97xRead16Ok⟩,⟨q97xRead17Ok,q97xRead18Ok⟩⟩,⟨⟨q97xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q97xRead20Ok,q97xRead21Ok⟩,⟨q97xRead22Ok,q97xRead23Ok⟩,q97xRead24Ok,q97xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q97xPay : BasicRead := ⟨⟨q97xRead26,q97xRead27⟩,⟨q97xRead28,q97xRead29⟩,(.right ⟨0x04000f5272c8280500000000000000000400084bfad36708,0x040017d0406c6213000000000000000004000d0659708361⟩ ⟨⟨0x0400027be2887ae3000000000000000004000234dfbf9431,0x040002969ebc886d00000000000000000400025b4efe7da0⟩,⟨0x0400000dd05f871a0000000000000000040000166765a63d,0x0400002eec745bbe000000000000000004000043a746dbbc⟩⟩),⟨0x040002ef799dd7550000000000000000040004596ea1674b,0x040002ef799dd7560000000000000000040004596ea1674c⟩,⟨0x04005a046257eb20000000000000000004002a85657b7037,0x04005a046257eb21000000000000000004002a85657b7038⟩⟩
theorem q97xPayValid : q97xPay.Valid 2 := ⟨⟨q97xRead26Ok,q97xRead27Ok⟩,⟨q97xRead28Ok,q97xRead29Ok⟩⟩
theorem q97xCheck : Mixed.LeafData.basic q97xLeaf 2 pMidEight .post q97xInput q97xPay = true := by decide +kernel
theorem q97xDone  : Solved pMidEight .post 1 2 q97xInput := Mixed.basic q97xLeafValid q97xPayValid q97xCheck
end FreeOrder.FullInfo.Packed.GenEightPost
