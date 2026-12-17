import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q19xRead1 : Source := (Grid.page23040.discount.slice 0 1)
private theorem q19xRead1Ok : q19xRead1.Valid 1 Sample.v :=
  (Grid.verified23040.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q19xRead2 : Source := (Grid.page24576.discount.slice 0 1)
private theorem q19xRead2Ok : q19xRead2.Valid 1 Sample.v :=
  (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q19xRead3 : Source := (Grid.page0.discount.slice 308 1)
private theorem q19xRead3Ok : q19xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=308) (m:=1) (by decide +kernel))
private def q19xRead4 : Source := (Grid.page0.discount.slice 309 1)
private theorem q19xRead4Ok : q19xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=309) (m:=1) (by decide +kernel))
private def q19xRead5 : Source := (Grid.page3072.discount.slice 223 1)
private theorem q19xRead5Ok : q19xRead5.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=223) (m:=1) (by decide +kernel))
private def q19xRead6 : Source := (Grid.page3072.discount.slice 224 1)
private theorem q19xRead6Ok : q19xRead6.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=224) (m:=1) (by decide +kernel))
private def q19xRead7 : Source := (Grid.page20992.discount.slice 304 1)
private theorem q19xRead7Ok : q19xRead7.Valid 1 Sample.v :=
  (Grid.verified20992.1.slice (i:=304) (m:=1) (by decide +kernel))
private def q19xRead8 : Source := (Grid.page23552.discount.slice 450 1)
private theorem q19xRead8Ok : q19xRead8.Valid 1 Sample.v :=
  (Grid.verified23552.1.slice (i:=450) (m:=1) (by decide +kernel))
private def q19xRead9 : Source := (Grid.aux512.phi.slice 61 1)
private theorem q19xRead9Ok : q19xRead9.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=61) (m:=1) (by decide +kernel))
private def q19xRead10 : Source := (Grid.aux512.dphi.slice 61 1)
private theorem q19xRead10Ok : q19xRead10.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=61) (m:=1) (by decide +kernel))
private def q19xRead11 : Source := (Grid.aux512.dphi.slice 62 1)
private theorem q19xRead11Ok : q19xRead11.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=62) (m:=1) (by decide +kernel))
private def q19xRead12 : Source := (Grid.aux1536.phi.slice 207 1)
private theorem q19xRead12Ok : q19xRead12.Valid 1 Sample.phi :=
  (Grid.certified1536.phi.slice (i:=207) (m:=1) (by decide +kernel))
private def q19xRead13 : Source := (Grid.aux1536.dphi.slice 207 1)
private theorem q19xRead13Ok : q19xRead13.Valid 1 Sample.dphi :=
  (Grid.certified1536.dphi.slice (i:=207) (m:=1) (by decide +kernel))
private def q19xRead14 : Source := (Grid.aux1536.dphi.slice 208 1)
private theorem q19xRead14Ok : q19xRead14.Valid 1 Sample.dphi :=
  (Grid.certified1536.dphi.slice (i:=208) (m:=1) (by decide +kernel))
private def q19xRead15 : Source := (Grid.aux512.sinc.slice 61 1)
private theorem q19xRead15Ok : q19xRead15.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=61) (m:=1) (by decide +kernel))
private def q19xRead16 : Source := (Grid.aux1536.sinc.slice 208 1)
private theorem q19xRead16Ok : q19xRead16.Valid 1 Sample.sinc :=
  (Grid.certified1536.sinc.slice (i:=208) (m:=1) (by decide +kernel))
private def q19xRead17 : Source := (Grid.aux512.th.slice 61 1)
private theorem q19xRead17Ok : q19xRead17.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=61) (m:=1) (by decide +kernel))
private def q19xRead18 : Source := (Grid.aux1536.th.slice 208 1)
private theorem q19xRead18Ok : q19xRead18.Valid 1 Sample.th :=
  (Grid.certified1536.th.slice (i:=208) (m:=1) (by decide +kernel))
private def q19xRead19 : Source := (Grid.page23552.discount.slice 256 1)
private theorem q19xRead19Ok : q19xRead19.Valid 1 Sample.v :=
  (Grid.verified23552.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q19xRead20 : Source := (Grid.page23040.price.slice 0 1)
private theorem q19xRead20Ok : q19xRead20.Valid 1 Sample.U :=
  (Grid.verified23040.2.slice (i:=0) (m:=1) (by decide +kernel))
private def q19xRead21 : Source := (Grid.page24576.price.slice 1 1)
private theorem q19xRead21Ok : q19xRead21.Valid 1 Sample.U :=
  (Grid.verified24576.2.slice (i:=1) (m:=1) (by decide +kernel))
private def q19xRead22 : Source := (Grid.page23552.price.slice 256 1)
private theorem q19xRead22Ok : q19xRead22.Valid 1 Sample.U :=
  (Grid.verified23552.2.slice (i:=256) (m:=1) (by decide +kernel))
private def q19xRead23 : Source := (Grid.page23552.price.slice 257 1)
private theorem q19xRead23Ok : q19xRead23.Valid 1 Sample.U :=
  (Grid.verified23552.2.slice (i:=257) (m:=1) (by decide +kernel))
private def q19xRead24 : Source := (Grid.page2048.discount.slice 151 1)
private theorem q19xRead24Ok : q19xRead24.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=151) (m:=1) (by decide +kernel))
private def q19xRead25 : Source := (Grid.page512.discount.slice 111 1)
private theorem q19xRead25Ok : q19xRead25.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=111) (m:=1) (by decide +kernel))
private def q19xRead26 : Source := (Grid.page512.discount.slice 61 1)
private theorem q19xRead26Ok : q19xRead26.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=61) (m:=1) (by decide +kernel))
private def q19xRead27 : Source := (Grid.page1536.discount.slice 207 1)
private theorem q19xRead27Ok : q19xRead27.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=207) (m:=1) (by decide +kernel))
private def q19xRead28 : Source := (Grid.page2048.discount.slice 97 1)
private theorem q19xRead28Ok : q19xRead28.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=97) (m:=1) (by decide +kernel))
private def q19xRead29 : Source := (Grid.page4096.discount.slice 0 1)
private theorem q19xRead29Ok : q19xRead29.Valid 1 Sample.v :=
  (Grid.verified4096.1.slice (i:=0) (m:=1) (by decide +kernel))
def q19xInput : Cubes := ⟨⟨⟨0x040005a000000000,true⟩,⟨0x0400060000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000220e3924929,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000145c9034af8,true⟩⟩⟩
def q19xLeaf : LeafData := ⟨⟨⟨q19xRead1,q19xRead2⟩,⟨⟨0x0400001340000000,true⟩,⟨q19xRead3,q19xRead4⟩⟩,⟨⟨0x040000cdf0000000,true⟩,⟨q19xRead5,q19xRead6⟩⟩,⟨0x040004ffffffffec,0x04000724924924b3⟩,⟨q19xRead7,q19xRead8⟩,⟨⟨q19xRead9,⟨q19xRead10,q19xRead11⟩⟩,⟨q19xRead12,⟨q19xRead13,q19xRead14⟩⟩⟩,⟨q19xRead15,q19xRead16⟩,⟨q19xRead17,q19xRead18⟩,⟨⟨0x040001000088649a,0x0400010001ff4c35⟩,⟨0x040002947824bc0b,0x040003b209f1d850⟩,⟨0x0400007846280796,0x0400010000000000⟩,⟨0x040000ed68832322,true⟩,⟨0x04000107e1175234,true⟩⟩⟩,⟨⟨q19xRead19,none⟩,⟨⟨q19xRead20,q19xRead21⟩,⟨q19xRead22,q19xRead23⟩,q19xRead24,q19xRead25,⟨0x04000100a2d9e5f5,0x04000100ed371c15⟩,⟨0x040002bca2ae9ac4,0x040002bca2c7bcfd⟩,⟨0x040002c968be22b0,0x040002c968d831a9⟩⟩,⟨⟨0x0400007846280796,0x0400010000000000,0x040000a3a87c2fb0,0x040000a3a87c2fb1⟩,⟨0x040000b38fc5bdcc,0x040000e08fb823ef,0x040000ca3975242f,0x040000ca39752430⟩,⟨0x040000fa93e12efb,0x040000fc3f993da8,0x040000fb7d06798c,0x040000fb7d06798d⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000fe0cbf4f0a,0x040000ff5df444bf,0x040000feceea8bbf,0x040000feceea8bc0⟩⟩,⟨0x040002bca2ae9ac4,0x040002c968d831a9,0x040002c375b6b785,0x040002c375b6b786⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨⟨0x040004ffffffffec,0x04000724924924b3,0x040005e1e1e1e1df,0x040005e1e1e1e1e0⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,0x0400000000000000,0x0400000000000000⟩⟩,none⟩
theorem q19xLeafValid : q19xLeaf.Valid 1 := ⟨⟨⟨q19xRead1Ok,q19xRead2Ok⟩,⟨q19xRead3Ok,q19xRead4Ok⟩,⟨q19xRead5Ok,q19xRead6Ok⟩,⟨q19xRead7Ok,q19xRead8Ok⟩,⟨⟨q19xRead9Ok,⟨q19xRead10Ok,q19xRead11Ok⟩⟩,⟨q19xRead12Ok,⟨q19xRead13Ok,q19xRead14Ok⟩⟩⟩,⟨q19xRead15Ok,q19xRead16Ok⟩,⟨q19xRead17Ok,q19xRead18Ok⟩⟩,⟨⟨q19xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q19xRead20Ok,q19xRead21Ok⟩,⟨q19xRead22Ok,q19xRead23Ok⟩,q19xRead24Ok,q19xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q19xPay : BasicRead := ⟨⟨q19xRead26,q19xRead27⟩,⟨q19xRead28,q19xRead29⟩,(.right ⟨0x0400279c3e24c91b,0x04003ce519183086⟩ ⟨⟨0x040002bca2ae9ac4,0x040002c968d831a9⟩,⟨0x0400001910bb82a3,0x040000596ad02546⟩⟩),⟨0x040002e26ca4f978,0x040002e26ca4f979⟩,⟨0x04011545b3017fbe,0x04011545b3017fbf⟩⟩
theorem q19xPayValid : q19xPay.Valid 1 := ⟨⟨q19xRead26Ok,q19xRead27Ok⟩,⟨q19xRead28Ok,q19xRead29Ok⟩⟩
theorem q19xCheck : Mixed.LeafData.basic q19xLeaf 1 pMidTen .post q19xInput q19xPay = true := by decide +kernel
theorem q19xDone  : Solved pMidTen .post 1 1 q19xInput := Mixed.basic q19xLeafValid q19xPayValid q19xCheck
end FreeOrder.FullInfo.Packed.GenMidTenPost
