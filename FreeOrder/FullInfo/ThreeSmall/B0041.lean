import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreeSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q41xRead1 : Source := ((Grid.page512.discount.append 512 Grid.page1536.discount).append 1024 (Grid.page1024.discount.append 512 Grid.page0.discount))
private theorem q41xRead1Ok : q41xRead1.Valid 2048 Sample.v := ((Grid.verified512.1.append Grid.verified1536.1).append (Grid.verified1024.1.append Grid.verified0.1))
private def q41xRead2 : Source := (q41xRead1.block 6 0x78005400540010002c001c0)
private theorem q41xRead2Ok : q41xRead2.Valid 6 Sample.v := (q41xRead1Ok.block (m:=6) (code:=0x78005400540010002c001c0) (by decide +kernel))
private def q41xRead3 : Source := ((Grid.page1024.discount.append 512 Grid.page1536.discount).append 1024 Grid.page512.discount)
private theorem q41xRead3Ok : q41xRead3.Valid 1536 Sample.v := ((Grid.verified1024.1.append Grid.verified1536.1).append Grid.verified512.1)
private def q41xRead4 : Source := (q41xRead3.block 6 0x4400200020005c003800080)
private theorem q41xRead4Ok : q41xRead4.Valid 6 Sample.v := (q41xRead3Ok.block (m:=6) (code:=0x4400200020005c003800080) (by decide +kernel))
private def q41xRead5 : Source := (Grid.page0.discount.pull 6 0x0)
private theorem q41xRead5Ok : q41xRead5.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x0)
private def q41xRead6 : Source := (Grid.page0.discount.pull 6 0x201008040201)
private theorem q41xRead6Ok : q41xRead6.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x201008040201)
private def q41xRead7 : Source := (q41xRead1.block 6 0x73704cc04cc00a802350160)
private theorem q41xRead7Ok : q41xRead7.Valid 6 Sample.v := (q41xRead1Ok.block (m:=6) (code:=0x73704cc04cc00a802350160) (by decide +kernel))
private def q41xRead8 : Source := (q41xRead1.block 6 0x73804cd04cd00a902360161)
private theorem q41xRead8Ok : q41xRead8.Valid 6 Sample.v := (q41xRead1Ok.block (m:=6) (code:=0x73804cd04cd00a902360161) (by decide +kernel))
private def q41xRead9 : Source := (q41xRead1.block 6 0x7610519051d00e10299019d)
private theorem q41xRead9Ok : q41xRead9.Valid 6 Sample.v := (q41xRead1Ok.block (m:=6) (code:=0x7610519051d00e10299019d) (by decide +kernel))
private def q41xRead10 : Source := (q41xRead3.block 6 0x43001e801eb05b00368006b)
private theorem q41xRead10Ok : q41xRead10.Valid 6 Sample.v := (q41xRead3Ok.block (m:=6) (code:=0x43001e801eb05b00368006b) (by decide +kernel))
private def q41xRead11 : Source := (Grid.aux0.phi.pull 6 0x1e170a03c2e14)
private theorem q41xRead11Ok : q41xRead11.Valid 6 Sample.phi :=
  (Grid.certified0.phi.short 6 0x1e170a03c2e14 (by decide +kernel))
private def q41xRead12 : Source := (Grid.aux0.dphi.pull 6 0x1e170a03c2e14)
private theorem q41xRead12Ok : q41xRead12.Valid 6 Sample.dphi :=
  (Grid.certified0.dphi.short 6 0x1e170a03c2e14 (by decide +kernel))
private def q41xRead13 : Source := (Grid.aux0.dphi.pull 6 0x20180a8403015)
private theorem q41xRead13Ok : q41xRead13.Valid 6 Sample.dphi :=
  (Grid.certified0.dphi.short 6 0x20180a8403015 (by decide +kernel))
private def q41xRead14 : Source := (Grid.aux0.phi.pull 6 0x3c26110784c22)
private theorem q41xRead14Ok : q41xRead14.Valid 6 Sample.phi :=
  (Grid.certified0.phi.short 6 0x3c26110784c22 (by decide +kernel))
private def q41xRead15 : Source := (Grid.aux0.dphi.pull 6 0x3c26110784c22)
private theorem q41xRead15Ok : q41xRead15.Valid 6 Sample.dphi :=
  (Grid.certified0.dphi.short 6 0x3c26110784c22 (by decide +kernel))
private def q41xRead16 : Source := (Grid.aux0.dphi.pull 6 0x3e271187c4e23)
private theorem q41xRead16Ok : q41xRead16.Valid 6 Sample.dphi :=
  (Grid.certified0.dphi.short 6 0x3e271187c4e23 (by decide +kernel))
private def q41xRead17 : Source := (Grid.aux0.sinc.pull 6 0x1e170a03c2e14)
private theorem q41xRead17Ok : q41xRead17.Valid 6 Sample.sinc :=
  (Grid.certified0.sinc.short 6 0x1e170a03c2e14 (by decide +kernel))
private def q41xRead18 : Source := (Grid.aux0.sinc.pull 6 0x3e271187c4e23)
private theorem q41xRead18Ok : q41xRead18.Valid 6 Sample.sinc :=
  (Grid.certified0.sinc.short 6 0x3e271187c4e23 (by decide +kernel))
private def q41xRead19 : Source := (Grid.aux0.th.pull 6 0x1e170a03c2e14)
private theorem q41xRead19Ok : q41xRead19.Valid 6 Sample.th :=
  (Grid.certified0.th.short 6 0x1e170a03c2e14 (by decide +kernel))
private def q41xRead20 : Source := (Grid.aux0.th.pull 6 0x3e271187c4e23)
private theorem q41xRead20Ok : q41xRead20.Valid 6 Sample.th :=
  (Grid.certified0.th.short 6 0x3e271187c4e23 (by decide +kernel))
private def q41xRead21 : Source := ((Grid.page1024.discount.append 512 Grid.page1536.discount).append 1024 (Grid.page512.discount.append 512 Grid.page0.discount))
private theorem q41xRead21Ok : q41xRead21.Valid 2048 Sample.v := ((Grid.verified1024.1.append Grid.verified1536.1).append (Grid.verified512.1.append Grid.verified0.1))
private def q41xRead22 : Source := (q41xRead21.block 6 0x7e001a001a0056003200020)
private theorem q41xRead22Ok : q41xRead22.Valid 6 Sample.v := (q41xRead21Ok.block (m:=6) (code:=0x7e001a001a0056003200020) (by decide +kernel))
private def q41xRead23 : Source := ((Grid.page512.price.append 512 Grid.page1536.price).append 1024 (Grid.page1024.price.append 512 Grid.page0.price))
private theorem q41xRead23Ok : q41xRead23.Valid 2048 Sample.U := ((Grid.verified512.2.append Grid.verified1536.2).append (Grid.verified1024.2.append Grid.verified0.2))
private def q41xRead24 : Source := (q41xRead23.block 6 0x78005400540010002c001c0)
private theorem q41xRead24Ok : q41xRead24.Valid 6 Sample.U := (q41xRead23Ok.block (m:=6) (code:=0x78005400540010002c001c0) (by decide +kernel))
private def q41xRead25 : Source := ((Grid.page1024.price.append 512 Grid.page1536.price).append 1024 Grid.page512.price)
private theorem q41xRead25Ok : q41xRead25.Valid 1536 Sample.U := ((Grid.verified1024.2.append Grid.verified1536.2).append Grid.verified512.2)
private def q41xRead26 : Source := (q41xRead25.block 6 0x4410201020105c103810081)
private theorem q41xRead26Ok : q41xRead26.Valid 6 Sample.U := (q41xRead25Ok.block (m:=6) (code:=0x4410201020105c103810081) (by decide +kernel))
private def q41xRead27 : Source := ((Grid.page1024.price.append 512 Grid.page1536.price).append 1024 (Grid.page512.price.append 512 Grid.page0.price))
private theorem q41xRead27Ok : q41xRead27.Valid 2048 Sample.U := ((Grid.verified1024.2.append Grid.verified1536.2).append (Grid.verified512.2.append Grid.verified0.2))
private def q41xRead28 : Source := (q41xRead27.block 6 0x7e001a001a0056003200020)
private theorem q41xRead28Ok : q41xRead28.Valid 6 Sample.U := (q41xRead27Ok.block (m:=6) (code:=0x7e001a001a0056003200020) (by decide +kernel))
private def q41xRead29 : Source := (q41xRead27.block 6 0x7e101a101a1056103210021)
private theorem q41xRead29Ok : q41xRead29.Valid 6 Sample.U := (q41xRead27Ok.block (m:=6) (code:=0x7e101a101a1056103210021) (by decide +kernel))
private def q41xRead30 : Source := (Grid.page0.discount.pull 6 0x409040101606)
private theorem q41xRead30Ok : q41xRead30.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x409040101606)
private def q41xRead31 : Source := (Grid.page0.discount.pull 6 0x204018080a02)
private theorem q41xRead31Ok : q41xRead31.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x204018080a02)
private def q41xRead32 : Source := (Grid.page0.discount.pull 6 0x1e170a03c2e14)
private theorem q41xRead32Ok : q41xRead32.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x1e170a03c2e14)
private def q41xRead33 : Source := (Grid.page0.discount.pull 6 0x3c26110784c22)
private theorem q41xRead33Ok : q41xRead33.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x3c26110784c22)
private def q41xRead34 : Source := (Grid.page0.discount.pull 6 0x201b0c0443817)
private theorem q41xRead34Ok : q41xRead34.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x201b0c0443817)
private def q41xRead35 : Source := (Grid.page0.discount.pull 6 0x422f1508c6229)
private theorem q41xRead35Ok : q41xRead35.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x422f1508c6229)
def q41xInput : Cubes := ⟨⟨⟨packedWord(6,39,288230479230926848,0x3c0000000078000000006000000002a000000002400000000),true⟩,⟨packedWord(6,39,288230530770534400,0x3c0000000078000000006000000002a000000002400000000),true⟩⟩,⟨⟨packedWord(6,0,288230398141944299,0x0),true⟩,⟨packedWord(6,0,288230409137060578,0x0),true⟩⟩,⟨⟨packedWord(6,37,288230582310141952,0x18000000008000000000000000003000000001000000000),true⟩,⟨packedWord(6,37,288230651029618688,0x10000000004000000000000000002000000000800000000),true⟩⟩,⟨⟨packedWord(6,38,288230513590665216,0x20000000008000000001000000000c000000001000000000),true⟩,⟨packedWord(6,38,288230651029618688,0x200000000080000000000000000008000000000000000000),true⟩⟩⟩
def q41xLeaf : LeafData := ⟨⟨⟨q41xRead2,q41xRead4⟩,⟨⟨packedWord(6,0,288230376151711744,0x0),true⟩,⟨q41xRead5,q41xRead6⟩⟩,⟨⟨packedWord(6,39,288230459635138560,0x395000000072a00000005c400000027f00000002290000000),true⟩,⟨q41xRead7,q41xRead8⟩⟩,⟨packedWord(6,0,288267026539303477,0x0),packedWord(6,0,288285351733101845,0x0)⟩,⟨q41xRead9,q41xRead10⟩,⟨⟨q41xRead11,⟨q41xRead12,q41xRead13⟩⟩,⟨q41xRead14,⟨q41xRead15,q41xRead16⟩⟩⟩,⟨q41xRead17,q41xRead18⟩,⟨q41xRead19,q41xRead20⟩,⟨⟨packedWord(6,42,288232196643829192,0xa14811f3bbc42488da856106e566e3c90cf3d3cfc800000000000b3358cf32d),packedWord(6,43,288232333396509367,0x24403ca100a0575eeec79c0ac76fe33b461c45a686bc00000000000f86ddcadf9)⟩,⟨packedWord(6,42,288249491129933460,0x1ea6a19922b7b17519915cc7149d5c11aaf60d84cd92812efcacd),packedWord(6,42,288259742206774190,0x2db6ca062a9b756e08a2e5296dc5468afeaffcb7739b91a71e59f)⟩,⟨packedWord(6,40,288233894588920627,0xcccccccccd00000000005b05b05b05cccccccccd00000000005b05b05b05),packedWord(6,41,288234285526388281,0x38e38e38e3a000000000038e38e38e3f1c71c71c74000000000071c71c71c7)⟩,⟨packedWord(6,0,288230376151711744,0x0),true⟩,⟨packedWord(6,36,288230764887560032,0xaaee1ebd557d83769d000000000aaee1ebd557d83769d),true⟩⟩⟩,⟨⟨q41xRead22,none⟩,⟨⟨q41xRead24,q41xRead26⟩,⟨q41xRead28,q41xRead29⟩,q41xRead30,q41xRead31,⟨packedWord(6,43,288233314325521661,0x279ac5b93720868d13490110d1a269202874a9272bec00000000001681e0f58ab),packedWord(6,44,288233570697876447,0x844e0d023130ab63c4a4f20ab63c4a4f22f18af3251a000000000001e1794fab1a)⟩,⟨packedWord(6,36,288231198302654383,0x5ca0408b95ca0408b91a5435cc09860627dd2d1507f38),packedWord(6,36,288231198302777336,0x5ca0426365ca0426361a543650b9860658d72d1508d76)⟩,⟨packedWord(6,36,288231201312748052,0x6dd69ea666dd69ea6621de62934af420301338086a258),packedWord(6,36,288231201312871906,0x6dd6a0d976dd6a0d9721de633edaf42068d138086b426)⟩⟩,⟨⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,31,288231465451157218,0x3c6a8ded0000000078b85a07e3546f6800000003c5c2d03),packedWord(6,31,288231469513181255,0x3cde3a5900000000510e7677e6f1d2c8000000028873b3b),packedWord(6,31,288231467563021207,0x3f2ed6f68000000064f99da3f976b7b40000000327cced1),packedWord(6,31,288231467563021208,0x3f2ed6f68000000064f99da3f976b7b40000000327cced1)⟩,⟨packedWord(6,36,288230546274108498,0x87eeba3d787eeba3d733dcc60cdc440850aa4f0a396e0),packedWord(6,36,288230553124355538,0x8c246ad718c246ad7135855208bca302d167518aa72fa),packedWord(6,36,288230549671763925,0x8a0841a988a0841a9834b064b89c736d802e504984b46),packedWord(6,36,288230549671763926,0x8a0841a988a0841a9834b064b89c736d802e504984b46)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,35,288231271791102818,0x6ec84da58b016fc68e130e84b9f68651840e07ac0ff),packedWord(6,36,288231297555824012,0x59b8f9b1b0000000003ee9a480e867003919327d7e3c20d412dead),packedWord(6,35,288231285682653364,0x144e141a30000000007d88feb516d4e17059a9b6bc8f0a2c30e85),packedWord(6,35,288231285682653365,0x144e141a30000000007d88feb516d4e17059a9b6bc8f0a2c30e85)⟩⟩,⟨packedWord(6,36,288231198302654383,0x5ca0408b95ca0408b91a5435cc09860627dd2d1507f38),packedWord(6,36,288231201312871906,0x6dd6a0d976dd6a0d9721de633edaf42068d138086b426),packedWord(6,36,288231199671951569,0x655df5b76655df5b761e2a3e780a3fbf9de932a6646ce),packedWord(6,36,288231199671951570,0x655df5b76655df5b761e2a3e780a3fbf9de932a6646ce)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q41xLeafValid : q41xLeaf.Valid 6 := ⟨⟨⟨q41xRead2Ok,q41xRead4Ok⟩,⟨q41xRead5Ok,q41xRead6Ok⟩,⟨q41xRead7Ok,q41xRead8Ok⟩,⟨q41xRead9Ok,q41xRead10Ok⟩,⟨⟨q41xRead11Ok,⟨q41xRead12Ok,q41xRead13Ok⟩⟩,⟨q41xRead14Ok,⟨q41xRead15Ok,q41xRead16Ok⟩⟩⟩,⟨q41xRead17Ok,q41xRead18Ok⟩,⟨q41xRead19Ok,q41xRead20Ok⟩⟩,⟨⟨q41xRead22Ok,(by intro t ht; cases ht)⟩,⟨⟨q41xRead24Ok,q41xRead26Ok⟩,⟨q41xRead28Ok,q41xRead29Ok⟩,q41xRead30Ok,q41xRead31Ok⟩⟩,(by intro t ht; cases ht)⟩
def q41xPay : BasicRead := ⟨⟨q41xRead32,q41xRead33⟩,⟨q41xRead34,q41xRead35⟩,(.right ⟨packedWord(6,37,288231434849601623,0xbfd94403c5feca201e0ea9a82f4e68ce7a0bc614688be9),packedWord(6,37,288231533207828192,0xb0e45f40358722fa018c7a10b80249f631e1055a284d94)⟩ ⟨⟨packedWord(6,36,288231198302654383,0x5ca0408b95ca0408b91a5435cc09860627dd2d1507f38),packedWord(6,36,288231201312871906,0x6dd6a0d976dd6a0d9721de633edaf42068d138086b426)⟩,⟨packedWord(6,35,288231327141312193,0x38d6eba1a90d77727d80288acc1e2d5f964c000000004854928cb),packedWord(6,36,288231360059555622,0x89c47fc520c7f92ee636b22246f91428bc980000000003b7d9d5c8)⟩⟩),⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩⟩
theorem q41xPayValid : q41xPay.Valid 6 := ⟨⟨q41xRead32Ok,q41xRead33Ok⟩,⟨q41xRead34Ok,q41xRead35Ok⟩⟩
theorem q41xCheck : Mixed.ExactPayment.tiny q41xLeaf 6 pMiddleThree .small q41xInput q41xPay = true := by decide +kernel
theorem q41xDone  : Solved pMiddleThree .small 1 6 q41xInput := Mixed.ExactPayment.tiny_sound q41xLeafValid q41xPayValid q41xCheck
end FreeOrder.FullInfo.Packed.GenThreeSmall
