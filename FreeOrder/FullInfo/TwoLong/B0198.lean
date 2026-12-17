import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q198xRead1 : Source := (Grid.page16384.discount.slice 128 1)
private theorem q198xRead1Ok : q198xRead1.Valid 1 Sample.v :=
  (Grid.verified16384.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q198xRead2 : Source := (Grid.page16896.discount.slice 0 1)
private theorem q198xRead2Ok : q198xRead2.Valid 1 Sample.v :=
  (Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q198xRead3 : Source := (Grid.page0.discount.slice 24 1)
private theorem q198xRead3Ok : q198xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=24) (m:=1) (by decide +kernel))
private def q198xRead4 : Source := (Grid.page0.discount.slice 25 1)
private theorem q198xRead4Ok : q198xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=25) (m:=1) (by decide +kernel))
private def q198xRead5 : Source := (Grid.page7680.discount.slice 299 1)
private theorem q198xRead5Ok : q198xRead5.Valid 1 Sample.v :=
  (Grid.verified7680.1.slice (i:=299) (m:=1) (by decide +kernel))
private def q198xRead6 : Source := (Grid.page7680.discount.slice 300 1)
private theorem q198xRead6Ok : q198xRead6.Valid 1 Sample.v :=
  (Grid.verified7680.1.slice (i:=300) (m:=1) (by decide +kernel))
private def q198xRead7 : Source := (Grid.page15872.discount.slice 318 1)
private theorem q198xRead7Ok : q198xRead7.Valid 1 Sample.v :=
  (Grid.verified15872.1.slice (i:=318) (m:=1) (by decide +kernel))
private def q198xRead8 : Source := (Grid.page16384.discount.slice 462 1)
private theorem q198xRead8Ok : q198xRead8.Valid 1 Sample.v :=
  (Grid.verified16384.1.slice (i:=462) (m:=1) (by decide +kernel))
private def q198xRead9 : Source := (Grid.aux0.phi.slice 49 1)
private theorem q198xRead9Ok : q198xRead9.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=49) (m:=1) (by decide +kernel))
private def q198xRead10 : Source := (Grid.aux0.dphi.slice 49 1)
private theorem q198xRead10Ok : q198xRead10.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=49) (m:=1) (by decide +kernel))
private def q198xRead11 : Source := (Grid.aux0.dphi.slice 50 1)
private theorem q198xRead11Ok : q198xRead11.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=50) (m:=1) (by decide +kernel))
private def q198xRead12 : Source := (Grid.aux256.phi.slice 65 1)
private theorem q198xRead12Ok : q198xRead12.Valid 1 Sample.phi :=
  (Grid.certified256.phi.slice (i:=65) (m:=1) (by decide +kernel))
private def q198xRead13 : Source := (Grid.aux256.dphi.slice 65 1)
private theorem q198xRead13Ok : q198xRead13.Valid 1 Sample.dphi :=
  (Grid.certified256.dphi.slice (i:=65) (m:=1) (by decide +kernel))
private def q198xRead14 : Source := (Grid.aux256.dphi.slice 66 1)
private theorem q198xRead14Ok : q198xRead14.Valid 1 Sample.dphi :=
  (Grid.certified256.dphi.slice (i:=66) (m:=1) (by decide +kernel))
private def q198xRead15 : Source := (Grid.aux0.sinc.slice 49 1)
private theorem q198xRead15Ok : q198xRead15.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=49) (m:=1) (by decide +kernel))
private def q198xRead16 : Source := (Grid.aux256.sinc.slice 66 1)
private theorem q198xRead16Ok : q198xRead16.Valid 1 Sample.sinc :=
  (Grid.certified256.sinc.slice (i:=66) (m:=1) (by decide +kernel))
private def q198xRead17 : Source := (Grid.aux0.th.slice 49 1)
private theorem q198xRead17Ok : q198xRead17.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=49) (m:=1) (by decide +kernel))
private def q198xRead18 : Source := (Grid.aux256.th.slice 66 1)
private theorem q198xRead18Ok : q198xRead18.Valid 1 Sample.th :=
  (Grid.certified256.th.slice (i:=66) (m:=1) (by decide +kernel))
private def q198xRead19 : Source := (Grid.page16384.discount.slice 320 1)
private theorem q198xRead19Ok : q198xRead19.Valid 1 Sample.v :=
  (Grid.verified16384.1.slice (i:=320) (m:=1) (by decide +kernel))
private def q198xRead20 : Source := (Grid.page16384.price.slice 128 1)
private theorem q198xRead20Ok : q198xRead20.Valid 1 Sample.U :=
  (Grid.verified16384.2.slice (i:=128) (m:=1) (by decide +kernel))
private def q198xRead21 : Source := (Grid.page16896.price.slice 1 1)
private theorem q198xRead21Ok : q198xRead21.Valid 1 Sample.U :=
  (Grid.verified16896.2.slice (i:=1) (m:=1) (by decide +kernel))
private def q198xRead22 : Source := (Grid.page16384.price.slice 320 1)
private theorem q198xRead22Ok : q198xRead22.Valid 1 Sample.U :=
  (Grid.verified16384.2.slice (i:=320) (m:=1) (by decide +kernel))
private def q198xRead23 : Source := (Grid.page16384.price.slice 321 1)
private theorem q198xRead23Ok : q198xRead23.Valid 1 Sample.U :=
  (Grid.verified16384.2.slice (i:=321) (m:=1) (by decide +kernel))
private def q198xRead24 : Source := (Grid.page0.discount.slice 180 1)
private theorem q198xRead24Ok : q198xRead24.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=180) (m:=1) (by decide +kernel))
private def q198xRead25 : Source := (Grid.page0.discount.slice 48 1)
private theorem q198xRead25Ok : q198xRead25.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=48) (m:=1) (by decide +kernel))
private def q198xRead26 : Source := (Grid.page0.discount.slice 49 1)
private theorem q198xRead26Ok : q198xRead26.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=49) (m:=1) (by decide +kernel))
private def q198xRead27 : Source := (Grid.page0.discount.slice 321 1)
private theorem q198xRead27Ok : q198xRead27.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=321) (m:=1) (by decide +kernel))
private def q198xRead28 : Source := (Grid.page0.discount.slice 156 1)
private theorem q198xRead28Ok : q198xRead28.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=156) (m:=1) (by decide +kernel))
private def q198xRead29 : Source := (Grid.page512.discount.slice 5 1)
private theorem q198xRead29Ok : q198xRead29.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=5) (m:=1) (by decide +kernel))
def q198xInput : Cubes := ⟨⟨⟨0x0400040800000000,true⟩,⟨0x0400042000000000,true⟩⟩,⟨⟨0x04000003126e978d,true⟩,⟨0x040000051eb851ec,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003edf0000000,true⟩⟩,⟨⟨0x040000f000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q198xLeaf : LeafData := ⟨⟨⟨q198xRead1,q198xRead2⟩,⟨⟨0x0400000180000000,true⟩,⟨q198xRead3,q198xRead4⟩⟩,⟨⟨0x040001f2b0000000,true⟩,⟨q198xRead5,q198xRead6⟩⟩,⟨0x040031fffffffb50,0x0400535555555dcd⟩,⟨q198xRead7,q198xRead8⟩,⟨⟨q198xRead9,⟨q198xRead10,q198xRead11⟩⟩,⟨q198xRead12,⟨q198xRead13,q198xRead14⟩⟩⟩,⟨q198xRead15,q198xRead16⟩,⟨q198xRead17,q198xRead18⟩,⟨⟨0x04000100118adc9a,0x04000100182d4f93⟩,⟨0x04001899c943c0ac,0x0400291db0d370d9⟩,⟨0x04000041263072c6,0x0400010000000000⟩,⟨0x040000fe819ca2e2,true⟩,⟨0x04000166d44ce5a8,true⟩⟩⟩,⟨⟨q198xRead19,none⟩,⟨⟨q198xRead20,q198xRead21⟩,⟨q198xRead22,q198xRead23⟩,q198xRead24,q198xRead25,⟨0x0400010434b1a2fb,0x04000104a06df5f1⟩,⟨0x040002523cb110f7,0x040002523cc3255f⟩,⟨0x0400025b4eebdad5,0x0400025b4efe7da0⟩⟩,⟨⟨0x04000041263072c6,0x0400010000000000,0x04000067dd9d6225,0x04000067dd9d6226⟩,⟨0x040000ed58df3551,0x040000fcf6e4ae0b,0x040000f6499ab816,0x040000f6499ab817⟩,⟨0x040000e75b8390df,0x040000e95e2613f9,0x040000e861bf9eac,0x040000e861bf9ead⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000ef4e91d07a,0x040000fbed8f094e,0x040000f5bd80b018,0x040000f5bd80b019⟩⟩,⟨0x040002523cb110f7,0x0400025b4efe7da0,0x04000256d19632e5,0x04000256d19632e6⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨⟨0x040031fffffffb50,0x0400535555555dcd,0x0400000000000000,0x0400000000000000⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,0x0400000000000000,0x0400000000000000⟩⟩,none⟩
theorem q198xLeafValid : q198xLeaf.Valid 1 := ⟨⟨⟨q198xRead1Ok,q198xRead2Ok⟩,⟨q198xRead3Ok,q198xRead4Ok⟩,⟨q198xRead5Ok,q198xRead6Ok⟩,⟨q198xRead7Ok,q198xRead8Ok⟩,⟨⟨q198xRead9Ok,⟨q198xRead10Ok,q198xRead11Ok⟩⟩,⟨q198xRead12Ok,⟨q198xRead13Ok,q198xRead14Ok⟩⟩⟩,⟨q198xRead15Ok,q198xRead16Ok⟩,⟨q198xRead17Ok,q198xRead18Ok⟩⟩,⟨⟨q198xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q198xRead20Ok,q198xRead21Ok⟩,⟨q198xRead22Ok,q198xRead23Ok⟩,q198xRead24Ok,q198xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q198xPay : BasicRead := ⟨⟨q198xRead26,q198xRead27⟩,⟨q198xRead28,q198xRead29⟩,(.right ⟨0x04000afdd0e806ad,0x04000c4bf5093b49⟩ ⟨⟨0x040002523cb110f7,0x0400025b4efe7da0⟩,⟨0x04000013ed9a2740,0x0400004bd9dd275f⟩⟩),⟨0x04000d3b225b4f0c,0x04000d3b225b4f0d⟩,⟨0x04003854cea523ba,0x04003854cea523bb⟩⟩
theorem q198xPayValid : q198xPay.Valid 1 := ⟨⟨q198xRead26Ok,q198xRead27Ok⟩,⟨q198xRead28Ok,q198xRead29Ok⟩⟩
theorem q198xCheck : Mixed.Crossing.basic q198xLeaf 1 pMiddleTwo .long q198xInput q198xPay = true := by decide +kernel
theorem q198xDone  : Solved pMiddleTwo .long 1 1 q198xInput := Mixed.Crossing.basic_sound q198xLeafValid q198xPayValid q198xCheck
end FreeOrder.FullInfo.Packed.GenTwoLong
