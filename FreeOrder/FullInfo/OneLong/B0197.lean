import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q197xRead1 : Source := (Grid.page18432.discount.pull 2 0x0)
private theorem q197xRead1Ok : q197xRead1.Valid 2 Sample.v :=
  (Grid.verified18432.1.pullFull 2 0x0)
private def q197xRead2 : Source := (Grid.page18432.discount.pull 2 0x300c0)
private theorem q197xRead2Ok : q197xRead2.Valid 2 Sample.v :=
  (Grid.verified18432.1.pullFull 2 0x300c0)
private def q197xRead3 : Source := (Grid.page0.discount.pull 2 0x2415)
private theorem q197xRead3Ok : q197xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2415)
private def q197xRead4 : Source := (Grid.page0.discount.pull 2 0x2616)
private theorem q197xRead4Ok : q197xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2616)
private def q197xRead5 : Source := ((Grid.page8704.discount.slice 333 1).append 1 (Grid.page9216.discount.slice 91 1))
private theorem q197xRead5Ok : q197xRead5.Valid 2 Sample.v :=
  ((Grid.verified8704.1.slice (i:=333) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=91) (m:=1) (by decide +kernel)))
private def q197xRead6 : Source := ((Grid.page8704.discount.slice 334 1).append 1 (Grid.page9216.discount.slice 92 1))
private theorem q197xRead6Ok : q197xRead6.Valid 2 Sample.v :=
  ((Grid.verified8704.1.slice (i:=334) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=92) (m:=1) (by decide +kernel)))
private def q197xRead7 : Source := (Grid.page16384.discount.pull 2 0x2de7f)
private theorem q197xRead7Ok : q197xRead7.Valid 2 Sample.v :=
  (Grid.verified16384.1.pullFull 2 0x2de7f)
private def q197xRead8 : Source := ((Grid.page16896.discount.slice 173 1).append 1 (Grid.page17408.discount.slice 75 1))
private theorem q197xRead8Ok : q197xRead8.Valid 2 Sample.v :=
  ((Grid.verified16896.1.slice (i:=173) (m:=1) (by decide +kernel)).append (Grid.verified17408.1.slice (i:=75) (m:=1) (by decide +kernel)))
private def q197xRead9 : Source := ((Grid.aux1536.phi.slice 18 1).append 1 (Grid.aux1280.phi.slice 52 1))
private theorem q197xRead9Ok : q197xRead9.Valid 2 Sample.phi :=
  ((Grid.certified1536.phi.slice (i:=18) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=52) (m:=1) (by decide +kernel)))
private def q197xRead10 : Source := ((Grid.aux1536.dphi.slice 18 1).append 1 (Grid.aux1280.dphi.slice 52 1))
private theorem q197xRead10Ok : q197xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified1536.dphi.slice (i:=18) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=52) (m:=1) (by decide +kernel)))
private def q197xRead11 : Source := ((Grid.aux1536.dphi.slice 19 1).append 1 (Grid.aux1280.dphi.slice 53 1))
private theorem q197xRead11Ok : q197xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified1536.dphi.slice (i:=19) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=53) (m:=1) (by decide +kernel)))
private def q197xRead12 : Source := ((Grid.aux1792.phi.slice 128 1).append 1 (Grid.aux1536.phi.slice 144 1))
private theorem q197xRead12Ok : q197xRead12.Valid 2 Sample.phi :=
  ((Grid.certified1792.phi.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.slice (i:=144) (m:=1) (by decide +kernel)))
private def q197xRead13 : Source := ((Grid.aux1792.dphi.slice 128 1).append 1 (Grid.aux1536.dphi.slice 144 1))
private theorem q197xRead13Ok : q197xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified1792.dphi.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=144) (m:=1) (by decide +kernel)))
private def q197xRead14 : Source := ((Grid.aux1792.dphi.slice 129 1).append 1 (Grid.aux1536.dphi.slice 145 1))
private theorem q197xRead14Ok : q197xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified1792.dphi.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=145) (m:=1) (by decide +kernel)))
private def q197xRead15 : Source := ((Grid.aux1536.sinc.slice 18 1).append 1 (Grid.aux1280.sinc.slice 52 1))
private theorem q197xRead15Ok : q197xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified1536.sinc.slice (i:=18) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=52) (m:=1) (by decide +kernel)))
private def q197xRead16 : Source := ((Grid.aux1792.sinc.slice 129 1).append 1 (Grid.aux1536.sinc.slice 145 1))
private theorem q197xRead16Ok : q197xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified1792.sinc.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=145) (m:=1) (by decide +kernel)))
private def q197xRead17 : Source := ((Grid.aux1536.th.slice 18 1).append 1 (Grid.aux1280.th.slice 52 1))
private theorem q197xRead17Ok : q197xRead17.Valid 2 Sample.th :=
  ((Grid.certified1536.th.slice (i:=18) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.slice (i:=52) (m:=1) (by decide +kernel)))
private def q197xRead18 : Source := ((Grid.aux1792.th.slice 129 1).append 1 (Grid.aux1536.th.slice 145 1))
private theorem q197xRead18Ok : q197xRead18.Valid 2 Sample.th :=
  ((Grid.certified1792.th.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.slice (i:=145) (m:=1) (by decide +kernel)))
private def q197xRead19 : Source := (Grid.page18432.discount.pull 2 0x18060)
private theorem q197xRead19Ok : q197xRead19.Valid 2 Sample.v :=
  (Grid.verified18432.1.pullFull 2 0x18060)
private def q197xRead20 : Source := ((Grid.aux1536.phi.slice 197 1).append 1 (Grid.aux1280.phi.slice 222 1))
private theorem q197xRead20Ok : q197xRead20.Valid 2 Sample.phi :=
  ((Grid.certified1536.phi.slice (i:=197) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=222) (m:=1) (by decide +kernel)))
private def q197xRead21 : Source := ((Grid.aux1536.dphi.slice 197 1).append 1 (Grid.aux1280.dphi.slice 222 1))
private theorem q197xRead21Ok : q197xRead21.Valid 2 Sample.dphi :=
  ((Grid.certified1536.dphi.slice (i:=197) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=222) (m:=1) (by decide +kernel)))
private def q197xRead22 : Source := ((Grid.aux1536.dphi.slice 198 1).append 1 (Grid.aux1280.dphi.slice 223 1))
private theorem q197xRead22Ok : q197xRead22.Valid 2 Sample.dphi :=
  ((Grid.certified1536.dphi.slice (i:=198) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=223) (m:=1) (by decide +kernel)))
private def q197xRead23 : Source := (Grid.page18432.price.pull 2 0x0)
private theorem q197xRead23Ok : q197xRead23.Valid 2 Sample.U :=
  (Grid.verified18432.2.pullFull 2 0x0)
private def q197xRead24 : Source := (Grid.page18432.price.pull 2 0x302c1)
private theorem q197xRead24Ok : q197xRead24.Valid 2 Sample.U :=
  (Grid.verified18432.2.pullFull 2 0x302c1)
private def q197xRead25 : Source := (Grid.page18432.price.pull 2 0x18060)
private theorem q197xRead25Ok : q197xRead25.Valid 2 Sample.U :=
  (Grid.verified18432.2.pullFull 2 0x18060)
private def q197xRead26 : Source := (Grid.page18432.price.pull 2 0x18261)
private theorem q197xRead26Ok : q197xRead26.Valid 2 Sample.U :=
  (Grid.verified18432.2.pullFull 2 0x18261)
private def q197xRead27 : Source := (Grid.page0.discount.pull 2 0x6c3e)
private theorem q197xRead27Ok : q197xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x6c3e)
private def q197xRead28 : Source := ((Grid.aux1536.psi.slice 197 1).append 1 (Grid.aux1280.psi.slice 222 1))
private theorem q197xRead28Ok : q197xRead28.Valid 2 Sample.psi :=
  ((Grid.certified1536.psi.slice (i:=197) (m:=1) (by decide +kernel)).append (Grid.certified1280.psi.slice (i:=222) (m:=1) (by decide +kernel)))
private def q197xRead29 : Source := ((Grid.aux1536.psi.slice 198 1).append 1 (Grid.aux1280.psi.slice 223 1))
private theorem q197xRead29Ok : q197xRead29.Valid 2 Sample.psi :=
  ((Grid.certified1536.psi.slice (i:=198) (m:=1) (by decide +kernel)).append (Grid.certified1280.psi.slice (i:=223) (m:=1) (by decide +kernel)))
private def q197xRead30 : Source := ((Grid.aux1536.psi.slice 18 1).append 1 (Grid.aux1280.psi.slice 52 1))
private theorem q197xRead30Ok : q197xRead30.Valid 2 Sample.psi :=
  ((Grid.certified1536.psi.slice (i:=18) (m:=1) (by decide +kernel)).append (Grid.certified1280.psi.slice (i:=52) (m:=1) (by decide +kernel)))
private def q197xRead31 : Source := ((Grid.aux1792.psi.slice 129 1).append 1 (Grid.aux1536.psi.slice 145 1))
private theorem q197xRead31Ok : q197xRead31.Valid 2 Sample.psi :=
  ((Grid.certified1792.psi.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1536.psi.slice (i:=145) (m:=1) (by decide +kernel)))
private def q197xRead32 : Source := ((Grid.page1536.discount.slice 18 1).append 1 (Grid.page1024.discount.slice 308 1))
private theorem q197xRead32Ok : q197xRead32.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=18) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=308) (m:=1) (by decide +kernel)))
private def q197xRead33 : Source := (Grid.page1536.discount.pull 2 0x12180)
private theorem q197xRead33Ok : q197xRead33.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x12180)
private def q197xRead34 : Source := (Grid.page1536.discount.pull 2 0x10f3)
private theorem q197xRead34Ok : q197xRead34.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x10f3)
private def q197xRead35 : Source := ((Grid.page1536.discount.slice 50 1).append 1 (Grid.page1024.discount.slice 335 1))
private theorem q197xRead35Ok : q197xRead35.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=50) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=335) (m:=1) (by decide +kernel)))
private def q197xRead36 : Source := (Grid.page1536.discount.pull 2 0x183b5)
private theorem q197xRead36Ok : q197xRead36.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x183b5)
private def q197xRead37 : Source := ((Grid.page1536.discount.slice 197 1).append 1 (Grid.page1024.discount.slice 478 1))
private theorem q197xRead37Ok : q197xRead37.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=197) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=478) (m:=1) (by decide +kernel)))
private def q197xRead38 : Source := ((Grid.page16384.discount.slice 410 1).append 1 (Grid.page16896.discount.slice 225 1))
private theorem q197xRead38Ok : q197xRead38.Valid 2 Sample.v :=
  ((Grid.verified16384.1.slice (i:=410) (m:=1) (by decide +kernel)).append (Grid.verified16896.1.slice (i:=225) (m:=1) (by decide +kernel)))
def q197xInput : Cubes := ⟨⟨⟨0x040004800000000000000000000000000400048000000000,true⟩,⟨0x040004980000000000000000000000000400048c00000000,true⟩⟩,⟨⟨0x040000024dd2f1aa000000000000000004000002b020c49c,true⟩,⟨0x04000002b020c49c000000000000000004000003126e978e,true⟩⟩,⟨⟨0x040024274000000000000000000000000400242740000000,true⟩,⟨0x040027153000000000000000000000000400271530000000,true⟩⟩,⟨⟨0x040000800000000000000000000000000400008000000000,true⟩,⟨0x040000900000000000000000000000000400009000000000,true⟩⟩⟩
def q197xLeaf : LeafData := ⟨⟨⟨q197xRead1,q197xRead2⟩,⟨⟨0x040000012000000000000000000000000400000150000000,true⟩,⟨q197xRead3,q197xRead4⟩⟩,⟨⟨0x04000245b0000000000000000000000004000234d0000000,true⟩,⟨q197xRead5,q197xRead6⟩⟩,⟨0x04005f3cf3cf307b000000000000000004005355555542ab,0x04006f1c71c71bad000000000000000004005f3cf3cf307c⟩,⟨q197xRead7,q197xRead8⟩,⟨⟨q197xRead9,⟨q197xRead10,q197xRead11⟩⟩,⟨q197xRead12,⟨q197xRead13,q197xRead14⟩⟩⟩,⟨q197xRead15,q197xRead16⟩,⟨q197xRead17,q197xRead18⟩,⟨⟨0x040001000cdb22eb0000000000000000040001000fbcdfa7,0x040001001261cca400000000000000000400010014ab60f4⟩,⟨0x04002eeff6425e9d00000000000000000400290b6651529c,0x040036e883a106fe000000000000000004002f033430dcef⟩,⟨0x040000068cda0b2f0000000000000000040000068cda0b2f,0x0400000714b967a300000000000000000400000714b967a3⟩,⟨0x040000fee19203700000000000000000040000feb14ebd0c,true⟩,⟨0x04000466b819eb76000000000000000004000464f4181f1e,true⟩⟩⟩,⟨⟨q197xRead19,(some ⟨⟨q197xRead20,⟨q197xRead21,q197xRead22⟩⟩,⟨q197xRead10,q197xRead14⟩,⟨⟨q197xRead9,⟨q197xRead10,q197xRead11⟩⟩,⟨q197xRead12,⟨q197xRead13,q197xRead14⟩⟩⟩⟩)⟩,⟨⟨q197xRead23,q197xRead24⟩,⟨q197xRead25,q197xRead26⟩,q197xRead27,q197xRead3,⟨0x040001029da92622000000000000000004000102be248b08,0x04000102e037c75c000000000000000004000102e037c75c⟩,⟨0x0400027be2887ae300000000000000000400027be2887ae3,0x0400027be29d2ecc00000000000000000400027be29d2ecc⟩,⟨0x040002831abe197100000000000000000400027f8a51240e,0x040002831ad3466200000000000000000400027f8a661514⟩⟩,⟨⟨0x040000068cda0b2f0000000000000000040000068cda0b2f,0x0400000714b967a300000000000000000400000714b967a3,0x04000006ce248cc9000000000000000004000006ce248cc9,0x04000006ce248cca000000000000000004000006ce248cca⟩,⟨0x040000b583457c550000000000000000040000ae44de8903,0x040000c126f497650000000000000000040000b98f48dcd5,0x040000bb4d5684b20000000000000000040000b3e03edf09,0x040000bb4d5684b30000000000000000040000b3e03edf0a⟩,⟨0x040000f000bb061c0000000000000000040000f000bb061c,0x040000f15a3efc3c0000000000000000040000f0b10d755e,0x040000f0b10d6ab20000000000000000040000f059cc60d2,0x040000f0b10d6ab30000000000000000040000f059cc60d3⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000b2801b5f050000000000000000040000b2801b5f05,0x040000bb739e17940000000000000000040000b912c7e223,0x040000b704de6f060000000000000000040000b5ca3ef783,0x040000b704de6f070000000000000000040000b5ca3ef784⟩⟩,⟨0x0400027be2887ae300000000000000000400027be2887ae3,0x040002831ad3466200000000000000000400027f8a661514,0x0400027f8a5b56da00000000000000000400027db965475c,0x0400027f8a5b56db00000000000000000400027db965475d⟩,⟨0x0400024da15f822400000000000000000400024da15f8224,0x040002bc0e0a136e00000000000000000400029bff3b1f95,0x04000281fcc510990000000000000000040002731da27830,0x04000281fcc5109a0000000000000000040002731da27831⟩,⟨⟨0x04005f3cf3cf307b000000000000000004005355555542ab,0x04006f1c71c71bad000000000000000004005f3cf3cf307c,0x04006690690688d90000000000000000040058e38e38d381,0x04006690690688da0000000000000000040058e38e38d382⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,0x0400024da15f822400000000000000000400024da15f8224,0x040002bc0e0a136e00000000000000000400029bff3b1f95⟩⟩,(some ⟨⟨⟨q197xRead28,q197xRead29⟩,⟨q197xRead10,q197xRead14⟩,⟨⟨q197xRead9,⟨q197xRead10,q197xRead11⟩⟩,⟨q197xRead12,⟨q197xRead13,q197xRead14⟩⟩⟩,⟨q197xRead30,q197xRead31⟩,⟨0x040000cf0e28f1d30000000000000000040000c8a4e56861,0x040000d89b2352550000000000000000040000d27a0f3400⟩⟩,⟨0x04000269f129adba0000000000000000040002674c631dd4,0x04000276aac12a67000000000000000004000270081744ca,0x040002703d5bee8f00000000000000000400026ba25ca17a,0x040002703d5bee9000000000000000000400026ba25ca17b⟩⟩)⟩
theorem q197xLeafValid : q197xLeaf.Valid 2 := ⟨⟨⟨q197xRead1Ok,q197xRead2Ok⟩,⟨q197xRead3Ok,q197xRead4Ok⟩,⟨q197xRead5Ok,q197xRead6Ok⟩,⟨q197xRead7Ok,q197xRead8Ok⟩,⟨⟨q197xRead9Ok,⟨q197xRead10Ok,q197xRead11Ok⟩⟩,⟨q197xRead12Ok,⟨q197xRead13Ok,q197xRead14Ok⟩⟩⟩,⟨q197xRead15Ok,q197xRead16Ok⟩,⟨q197xRead17Ok,q197xRead18Ok⟩⟩,⟨⟨q197xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q197xRead20Ok,⟨q197xRead21Ok,q197xRead22Ok⟩⟩,⟨q197xRead10Ok,q197xRead14Ok⟩,⟨⟨q197xRead9Ok,⟨q197xRead10Ok,q197xRead11Ok⟩⟩,⟨q197xRead12Ok,⟨q197xRead13Ok,q197xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q197xRead23Ok,q197xRead24Ok⟩,⟨q197xRead25Ok,q197xRead26Ok⟩,q197xRead27Ok,q197xRead3Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q197xRead28Ok,q197xRead29Ok⟩,⟨q197xRead10Ok,q197xRead14Ok⟩,⟨⟨q197xRead9Ok,⟨q197xRead10Ok,q197xRead11Ok⟩⟩,⟨q197xRead12Ok,⟨q197xRead13Ok,q197xRead14Ok⟩⟩⟩,⟨q197xRead30Ok,q197xRead31Ok⟩⟩)⟩
def q197xPay : RefinedRead := ⟨⟨q197xRead32,q197xRead33⟩,⟨q197xRead34,⟨q197xRead35,q197xRead36⟩,⟨q197xRead35,q197xRead36⟩⟩,⟨q197xRead37,⟨q197xRead32,q197xRead33⟩,⟨q197xRead32,q197xRead33⟩⟩,(.left ⟨q197xRead38,⟨q197xRead7,q197xRead8⟩,⟨q197xRead7,q197xRead8⟩⟩ ⟨0x0400003cd3f2e38b00000000000000000400003e65e3cd20,0x0400003fa9d4e67f000000000000000004000040a7e018a1,0x0400003e31a68d7900000000000000000400003f7cc3bc4e,0x0400003e31a68d7a00000000000000000400003f7cc3bc4f⟩ ⟨⟨0x0400010f1d669ea100000000000000000400010a8d416af9,0x0400012ffd616ecb000000000000000004000129fd301083,0x0400011e9cd90afc00000000000000000400011965243afc,0x0400011e9cd90afd00000000000000000400011965243afd⟩,⟨0x040000c0915a33150000000000000000040000c3a46092a1,0x040000d8ca6466f60000000000000000040000db4f490544,0x040000cbf66806840000000000000000040000cecd0a4d8f,0x040000cbf66806850000000000000000040000cecd0a4d90⟩⟩ ⟨⟨0x04000127a80fbe4e00000000000000000400012135efd87e,0x0400015f6ffa486c000000000000000004000156108aa797,0x04000141248a189d0000000000000000040001396ccf5e79,0x04000141248a189e0000000000000000040001396ccf5e7a⟩,⟨0x040000ace7ece2250000000000000000040000b147155cc1,0x040000d2944b7cb80000000000000000040000d5bbac5c2d,0x040000bde461cf970000000000000000040000c1ce526487,0x040000bde461cf980000000000000000040000c1ce526488⟩⟩ ⟨⟨0x040001673797dc6c00000000000000000400016004ec6765,0x040001ad7a5704280000000000000000040001a193240dd0,0x0400018737cb37ff00000000000000000400017e0142ccc1,0x0400018737cb380000000000000000000400017e0142ccc2⟩,⟨0x040000901923c983000000000000000004000094deb6fcf4,0x040000bbf05ad6e60000000000000000040000bf5d7467d3,0x040000a31fd0dec10000000000000000040000a776b63ece,0x040000a31fd0dec20000000000000000040000a776b63ecf⟩⟩),⟨⟨0x040002f88f0d5b240000000000000000040002abd19f4851,0x04000399b3b0000100000000000000000400032a749eb6eb,0x04000341c7eb3cc50000000000000000040002e5e9848721,0x04000341c7eb3cc60000000000000000040002e5e9848722⟩,⟨0x04005a046257eb20000000000000000004005a046257eb20,0x040062dd4e91c695000000000000000004005e564f3240a6,0x04005e564eec515c000000000000000004005c26ddf41fea,0x04005e564eec515d000000000000000004005c26ddf41feb⟩⟩⟩
theorem q197xPayValid : q197xPay.Valid 2 := ⟨⟨q197xRead32Ok,q197xRead33Ok⟩,⟨q197xRead34Ok,⟨q197xRead35Ok,q197xRead36Ok⟩,⟨q197xRead35Ok,q197xRead36Ok⟩⟩,⟨q197xRead37Ok,⟨q197xRead32Ok,q197xRead33Ok⟩,⟨q197xRead32Ok,q197xRead33Ok⟩⟩,⟨q197xRead38Ok,⟨q197xRead7Ok,q197xRead8Ok⟩,⟨q197xRead7Ok,q197xRead8Ok⟩⟩⟩
theorem q197xCheck : Mixed.LeafData.refined q197xLeaf 2 pMiddleOne .long q197xInput q197xPay = true := by decide +kernel
theorem q197xDone  : Solved pMiddleOne .long 1 2 q197xInput := Mixed.refined q197xLeafValid q197xPayValid q197xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
