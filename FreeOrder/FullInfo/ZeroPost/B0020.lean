import FreeOrder.FullInfo.ZeroPostChecks
import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q20xRead1 : Source := ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page26112.discount.slice 0 1))
private theorem q20xRead1Ok : q20xRead1.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified26112.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q20xRead2 : Source := ((Grid.page26112.discount.slice 0 1).append 1 (Grid.page27648.discount.slice 0 1))
private theorem q20xRead2Ok : q20xRead2.Valid 2 Sample.v :=
  ((Grid.verified26112.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified27648.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q20xRead3 : Source := (Grid.page0.discount.pull 2 0x806)
private theorem q20xRead3Ok : q20xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x806)
private def q20xRead4 : Source := (Grid.page0.discount.pull 2 0xa07)
private theorem q20xRead4Ok : q20xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xa07)
private def q20xRead5 : Source := ((Grid.page11264.discount.slice 40 1).append 1 (Grid.page11776.discount.slice 119 1))
private theorem q20xRead5Ok : q20xRead5.Valid 2 Sample.v :=
  ((Grid.verified11264.1.slice (i:=40) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=119) (m:=1) (by decide +kernel)))
private def q20xRead6 : Source := ((Grid.page11264.discount.slice 41 1).append 1 (Grid.page11776.discount.slice 120 1))
private theorem q20xRead6Ok : q20xRead6.Valid 2 Sample.v :=
  ((Grid.verified11264.1.slice (i:=41) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=120) (m:=1) (by decide +kernel)))
private def q20xRead7 : Source := ((Grid.page24064.discount.slice 111 1).append 1 (Grid.page25600.discount.slice 211 1))
private theorem q20xRead7Ok : q20xRead7.Valid 2 Sample.v :=
  ((Grid.verified24064.1.slice (i:=111) (m:=1) (by decide +kernel)).append (Grid.verified25600.1.slice (i:=211) (m:=1) (by decide +kernel)))
private def q20xRead8 : Source := ((Grid.page25600.discount.slice 499 1).append 1 (Grid.page27136.discount.slice 503 1))
private theorem q20xRead8Ok : q20xRead8.Valid 2 Sample.v :=
  ((Grid.verified25600.1.slice (i:=499) (m:=1) (by decide +kernel)).append (Grid.verified27136.1.slice (i:=503) (m:=1) (by decide +kernel)))
private def q20xRead9 : Source := (Grid.aux0.phi.pull 2 0x100c)
private theorem q20xRead9Ok : q20xRead9.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x100c (by decide +kernel))
private def q20xRead10 : Source := (Grid.aux0.dphi.pull 2 0x100c)
private theorem q20xRead10Ok : q20xRead10.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x100c (by decide +kernel))
private def q20xRead11 : Source := (Grid.aux0.dphi.pull 2 0x120d)
private theorem q20xRead11Ok : q20xRead11.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x120d (by decide +kernel))
private def q20xRead12 : Source := (Grid.aux256.phi.pull 2 0x5890)
private theorem q20xRead12Ok : q20xRead12.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x5890 (by decide +kernel))
private def q20xRead13 : Source := (Grid.aux256.dphi.pull 2 0x5890)
private theorem q20xRead13Ok : q20xRead13.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x5890 (by decide +kernel))
private def q20xRead14 : Source := (Grid.aux256.dphi.pull 2 0x5a91)
private theorem q20xRead14Ok : q20xRead14.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x5a91 (by decide +kernel))
private def q20xRead15 : Source := (Grid.aux0.sinc.pull 2 0x100c)
private theorem q20xRead15Ok : q20xRead15.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x100c (by decide +kernel))
private def q20xRead16 : Source := (Grid.aux256.sinc.pull 2 0x5a91)
private theorem q20xRead16Ok : q20xRead16.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0x5a91 (by decide +kernel))
private def q20xRead17 : Source := (Grid.aux0.th.pull 2 0x100c)
private theorem q20xRead17Ok : q20xRead17.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x100c (by decide +kernel))
private def q20xRead18 : Source := (Grid.aux256.th.pull 2 0x5a91)
private theorem q20xRead18Ok : q20xRead18.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0x5a91 (by decide +kernel))
private def q20xRead19 : Source := ((Grid.page25088.discount.slice 256 1).append 1 (Grid.page26624.discount.slice 256 1))
private theorem q20xRead19Ok : q20xRead19.Valid 2 Sample.v :=
  ((Grid.verified25088.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified26624.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q20xRead20 : Source := (Grid.aux0.phi.pull 2 0x104b6)
private theorem q20xRead20Ok : q20xRead20.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x104b6 (by decide +kernel))
private def q20xRead21 : Source := (Grid.aux0.dphi.pull 2 0x104b6)
private theorem q20xRead21Ok : q20xRead21.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x104b6 (by decide +kernel))
private def q20xRead22 : Source := (Grid.aux0.dphi.pull 2 0x106b7)
private theorem q20xRead22Ok : q20xRead22.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x106b7 (by decide +kernel))
private def q20xRead23 : Source := ((Grid.page24576.price.slice 0 1).append 1 (Grid.page26112.price.slice 0 1))
private theorem q20xRead23Ok : q20xRead23.Valid 2 Sample.U :=
  ((Grid.verified24576.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified26112.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q20xRead24 : Source := ((Grid.page26112.price.slice 1 1).append 1 (Grid.page27648.price.slice 1 1))
private theorem q20xRead24Ok : q20xRead24.Valid 2 Sample.U :=
  ((Grid.verified26112.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified27648.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q20xRead25 : Source := ((Grid.page25088.price.slice 256 1).append 1 (Grid.page26624.price.slice 256 1))
private theorem q20xRead25Ok : q20xRead25.Valid 2 Sample.U :=
  ((Grid.verified25088.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified26624.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q20xRead26 : Source := ((Grid.page25088.price.slice 257 1).append 1 (Grid.page26624.price.slice 257 1))
private theorem q20xRead26Ok : q20xRead26.Valid 2 Sample.U :=
  ((Grid.verified25088.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified26624.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q20xRead27 : Source := (Grid.page0.discount.pull 2 0xf09e)
private theorem q20xRead27Ok : q20xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xf09e)
private def q20xRead28 : Source := (Grid.page0.discount.pull 2 0x100d)
private theorem q20xRead28Ok : q20xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x100d)
private def q20xRead29 : Source := (Grid.aux0.psi.pull 2 0x104b6)
private theorem q20xRead29Ok : q20xRead29.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x104b6 (by decide +kernel))
private def q20xRead30 : Source := (Grid.aux0.psi.pull 2 0x106b7)
private theorem q20xRead30Ok : q20xRead30.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x106b7 (by decide +kernel))
private def q20xRead31 : Source := (Grid.aux0.psi.pull 2 0x100c)
private theorem q20xRead31Ok : q20xRead31.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x100c (by decide +kernel))
private def q20xRead32 : Source := (Grid.aux256.psi.pull 2 0x5a91)
private theorem q20xRead32Ok : q20xRead32.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x5a91 (by decide +kernel))
private def q20xRead33 : Source := (Grid.page0.discount.pull 2 0x100c)
private theorem q20xRead33Ok : q20xRead33.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x100c)
private def q20xRead34 : Source := (Grid.page0.discount.pull 2 0x25990)
private theorem q20xRead34Ok : q20xRead34.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x25990)
private def q20xRead35 : Source := (Grid.page0.discount.pull 2 0x3e2e)
private theorem q20xRead35Ok : q20xRead35.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3e2e)
private def q20xRead36 : Source := ((Grid.page512.discount.slice 50 1).append 1 (Grid.page0.discount.slice 422 1))
private theorem q20xRead36Ok : q20xRead36.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=50) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=422) (m:=1) (by decide +kernel)))
def q20xInput : Cubes := ⟨⟨⟨0x040006600000000000000000000000000400060000000000,true⟩,⟨0x040006c00000000000000000000000000400066000000000,true⟩⟩,⟨⟨0x0400000083126e97000000000000000004000000c49ba5e3,true⟩,⟨0x04000000c49ba5e30000000000000000040000010624dd2f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x0400186f8000000000000000000000000400186f80000000,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040018000000000000000000000000000400180000000000,true⟩⟩⟩
def q20xLeaf : LeafData := ⟨⟨⟨q20xRead1,q20xRead2⟩,⟨⟨0x040000004000000000000000000000000400000060000000,true⟩,⟨q20xRead3,q20xRead4⟩⟩,⟨⟨0x040002e7700000000000000000000000040002c280000000,true⟩,⟨q20xRead5,q20xRead6⟩⟩,⟨0x04014d555555e3b100000000000000000400fa0000001964,0x0401f40000021b11000000000000000004014d555555e3b2⟩,⟨q20xRead7,q20xRead8⟩,⟨⟨q20xRead9,⟨q20xRead10,q20xRead11⟩⟩,⟨q20xRead12,⟨q20xRead13,q20xRead14⟩⟩⟩,⟨q20xRead15,q20xRead16⟩,⟨q20xRead17,q20xRead18⟩,⟨⟨0x04000100001717d40000000000000000040001000030fc6c,0x04000100003861c9000000000000000004000100007d56dd⟩,⟨0x0400a671df885809000000000000000004007cc0af50244a,0x0400f9d4f147a82000000000000000000400a681cc7af3e8⟩,⟨0x0400000a79fe915200000000000000000400000a79fe9152,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000ffbe8a8cbc0000000000000000040000ff9dddd946,true⟩,⟨0x0400037ed20d317600000000000000000400037ed2018956,true⟩⟩⟩,⟨⟨q20xRead19,(some ⟨⟨q20xRead20,⟨q20xRead21,q20xRead22⟩⟩,⟨q20xRead10,q20xRead14⟩,⟨⟨q20xRead9,⟨q20xRead10,q20xRead11⟩⟩,⟨q20xRead12,⟨q20xRead13,q20xRead14⟩⟩⟩⟩)⟩,⟨⟨q20xRead23,q20xRead24⟩,⟨q20xRead25,q20xRead26⟩,q20xRead27,q20xRead28,⟨0x040001004cd320a00000000000000000040001006fd6c5b4,0x040001006fd6c69c000000000000000004000100a2d9e733⟩,⟨0x040002d30e133b2f0000000000000000040002c968bddfcc,0x040002d30e2dffc50000000000000000040002c968d7eec5⟩,⟨0x040002da40c7151c0000000000000000040002d30e137011,0x040002da40e262cf0000000000000000040002d30e2e34a7⟩⟩,⟨⟨0x0400000a79fe915200000000000000000400000a79fe9152,0x040001000000000000000000000000000400010000000000,0x04000014211a707a000000000000000004000014211a707a,0x04000014211a707b000000000000000004000014211a707b⟩,⟨0x040000ee83e751c10000000000000000040000e934b88f88,0x040000ff7d308afd0000000000000000040000ff3bfae534,0x040000f81c8729050000000000000000040000f51729cfa1,0x040000f81c8729060000000000000000040000f51729cfa2⟩,⟨0x040000fd68e3350f0000000000000000040000fc3f99367c,0x040000fe36cda8440000000000000000040000fd68e33a58,0x040000fdd94ecd9a0000000000000000040000fce1cca0f5,0x040000fdd94ecd9b0000000000000000040000fce1cca0f6⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000f5c4d78e300000000000000000040000f16134b632,0x040000ffb35adfd70000000000000000040000ff908a9d1c,0x040000fb7b9dc9090000000000000000040000f97adf3d38,0x040000fb7b9dc90a0000000000000000040000f97adf3d39⟩⟩,⟨0x040002d30e133b2f0000000000000000040002c968bddfcc,0x040002da40e262cf0000000000000000040002d30e2e34a7,0x040002d6ebff34930000000000000000040002ce940cbc5b,0x040002d6ebff34940000000000000000040002ce940cbc5c⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x04014d555555e3b100000000000000000400fa0000001964,0x0401f40000021b11000000000000000004014d555555e3b2,0x0401900000011300000000000000000004011db6db6dfbbc,0x0401900000011301000000000000000004011db6db6dfbbd⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q20xRead29,q20xRead30⟩,⟨q20xRead10,q20xRead14⟩,⟨⟨q20xRead9,⟨q20xRead10,q20xRead11⟩⟩,⟨q20xRead12,⟨q20xRead13,q20xRead14⟩⟩⟩,⟨q20xRead31,q20xRead32⟩,⟨0x040000f6bb3bbee00000000000000000040000f3b159ac18,0x040000ffbe7c9db40000000000000000040000ff9dbf02dc⟩⟩,⟨0x040002d19f1b93b20000000000000000040002c714b58af2,0x040002dbad93ef000000000000000000040002d50e5a1bad,0x040002d69d6f766f0000000000000000040002ce001f9717,0x040002d69d6f76700000000000000000040002ce001f9718⟩⟩)⟩
theorem q20xLeafValid : q20xLeaf.Valid 2 := ⟨⟨⟨q20xRead1Ok,q20xRead2Ok⟩,⟨q20xRead3Ok,q20xRead4Ok⟩,⟨q20xRead5Ok,q20xRead6Ok⟩,⟨q20xRead7Ok,q20xRead8Ok⟩,⟨⟨q20xRead9Ok,⟨q20xRead10Ok,q20xRead11Ok⟩⟩,⟨q20xRead12Ok,⟨q20xRead13Ok,q20xRead14Ok⟩⟩⟩,⟨q20xRead15Ok,q20xRead16Ok⟩,⟨q20xRead17Ok,q20xRead18Ok⟩⟩,⟨⟨q20xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q20xRead20Ok,⟨q20xRead21Ok,q20xRead22Ok⟩⟩,⟨q20xRead10Ok,q20xRead14Ok⟩,⟨⟨q20xRead9Ok,⟨q20xRead10Ok,q20xRead11Ok⟩⟩,⟨q20xRead12Ok,⟨q20xRead13Ok,q20xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q20xRead23Ok,q20xRead24Ok⟩,⟨q20xRead25Ok,q20xRead26Ok⟩,q20xRead27Ok,q20xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q20xRead29Ok,q20xRead30Ok⟩,⟨q20xRead10Ok,q20xRead14Ok⟩,⟨⟨q20xRead9Ok,⟨q20xRead10Ok,q20xRead11Ok⟩⟩,⟨q20xRead12Ok,⟨q20xRead13Ok,q20xRead14Ok⟩⟩⟩,⟨q20xRead31Ok,q20xRead32Ok⟩⟩)⟩
def q20xPay : BasicRead := ⟨⟨q20xRead33,q20xRead34⟩,⟨q20xRead35,q20xRead36⟩,(.right ⟨0x04004bbd73d7454f0000000000000000040036b3c3affa4e,0x040073cdf9177bc80000000000000000040053dae57fb331⟩ ⟨⟨0x040002d30e133b2f0000000000000000040002c968bddfcc,0x040002da40e262cf0000000000000000040002d30e2e34a7⟩,⟨0x040000028a411d3a0000000000000000040000027657b5a8,0x0400005b7f84fde700000000000000000400005a3e83aabc⟩⟩),⟨0x04000e25be6b7a06000000000000000004000abd384a02fd,0x04000e25be6b7a07000000000000000004000abd384a02fe⟩,⟨0x04024afc41c4b00100000000000000000401936dc331e0cd,0x04024afc41c4b00200000000000000000401936dc331e0ce⟩⟩
theorem q20xPayValid : q20xPay.Valid 2 := ⟨⟨q20xRead33Ok,q20xRead34Ok⟩,⟨q20xRead35Ok,q20xRead36Ok⟩⟩
theorem q20xCheck : Safe.LeafData.basic q20xLeaf 2 pMiddleZero .post q20xInput q20xPay = true := by decide +kernel
theorem q20xDone  : Solved pMiddleZero .post 1 2 q20xInput := Safe.basic q20xLeafValid q20xPayValid q20xCheck
end FreeOrder.FullInfo.Packed.GenZeroPost
