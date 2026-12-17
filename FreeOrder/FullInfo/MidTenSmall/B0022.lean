import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q22xRead1 : Source := (((Grid.page0.discount.append 512 Grid.page3072.discount).append 1024 (Grid.page6144.discount.append 512 Grid.page9216.discount)).append 2048 ((Grid.page12288.discount.append 512 Grid.page15360.discount).append 1024 (Grid.page18432.discount.append 512 Grid.page24576.discount)))
private theorem q22xRead1Ok : q22xRead1.Valid 4096 Sample.v := (((Grid.verified0.1.append Grid.verified3072.1).append (Grid.verified6144.1.append Grid.verified9216.1)).append ((Grid.verified12288.1.append Grid.verified15360.1).append (Grid.verified18432.1.append Grid.verified24576.1)))
private def q22xRead2 : Source := (q22xRead1.block 17 0xe000000080000000c000800040000000a00080006000400040002000000)
private theorem q22xRead2Ok : q22xRead2.Valid 17 Sample.v := (q22xRead1Ok.block (m:=17) (code:=0xe000000080000000c000800040000000a00080006000400040002000000) (by decide +kernel))
private def q22xRead3 : Source := ((((Grid.page3072.discount.append 512 Grid.page6144.discount).append 1024 (Grid.page9216.discount.append 512 Grid.page12288.discount)).append 2048 ((Grid.page15360.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page24576.discount.append 512 Grid.page49152.discount))).append 4096 Grid.page98304.discount)
private theorem q22xRead3Ok : q22xRead3.Valid 4608 Sample.v := ((((Grid.verified3072.1.append Grid.verified6144.1).append (Grid.verified9216.1.append Grid.verified12288.1)).append ((Grid.verified15360.1.append Grid.verified18432.1).append (Grid.verified24576.1.append Grid.verified49152.1))).append Grid.verified98304.1)
private def q22xRead4 : Source := (q22xRead3.block 17 0x10000e000e000c000c0006000c000a00060002000a00080006000400040002000000)
private theorem q22xRead4Ok : q22xRead4.Valid 17 Sample.v := (q22xRead3Ok.block (m:=17) (code:=0x10000e000e000c000c0006000c000a00060002000a00080006000400040002000000) (by decide +kernel))
private def q22xRead5 : Source := (Grid.page0.discount.pull 17 0x4d0012e004d25cc1004ce5d1a60b040000)
private theorem q22xRead5Ok : q22xRead5.Valid 17 Sample.v :=
  (Grid.verified0.1.pullFull 17 0x4d0012e004d25cc1004ce5d1a60b040000)
private def q22xRead6 : Source := (Grid.page0.discount.pull 17 0x100cd4032f00cd65ec200cd25f1b613080201)
private theorem q22xRead6Ok : q22xRead6.Valid 17 Sample.v :=
  (Grid.verified0.1.pullFull 17 0x100cd4032f00cd65ec200cd25f1b613080201)
private def q22xRead7 : Source := ((Grid.page0.discount.append 512 Grid.page1536.discount).append 1024 (Grid.page2560.discount.append 512 Grid.page3072.discount))
private theorem q22xRead7Ok : q22xRead7.Valid 2048 Sample.v := ((Grid.verified0.1.append Grid.verified1536.1).append (Grid.verified2560.1.append Grid.verified3072.1))
private def q22xRead8 : Source := (q22xRead7.block 17 0x6e0000006c6000006de06c60518000006da06c606710518051802e10000)
private theorem q22xRead8Ok : q22xRead8.Valid 17 Sample.v := (q22xRead7Ok.block (m:=17) (code:=0x6e0000006c6000006de06c60518000006da06c606710518051802e10000) (by decide +kernel))
private def q22xRead9 : Source := (q22xRead7.block 17 0x1000106e1000106c7000106df06c70519000106db06c706720519051902e20001)
private theorem q22xRead9Ok : q22xRead9.Valid 17 Sample.v := (q22xRead7Ok.block (m:=17) (code:=0x1000106e1000106c7000106df06c70519000106db06c706720519051902e20001) (by decide +kernel))
private def q22xRead10 : Source := ((((Grid.page0.discount.append 512 Grid.page2048.discount).append 1024 (Grid.page5632.discount.append 512 Grid.page5120.discount)).append 2048 ((Grid.page8192.discount.append 512 Grid.page11264.discount).append 1024 (Grid.page14336.discount.append 512 Grid.page17408.discount))).append 4096 Grid.page23552.discount)
private theorem q22xRead10Ok : q22xRead10.Valid 4608 Sample.v := ((((Grid.verified0.1.append Grid.verified2048.1).append (Grid.verified5632.1.append Grid.verified5120.1)).append ((Grid.verified8192.1.append Grid.verified11264.1).append (Grid.verified14336.1.append Grid.verified17408.1))).append Grid.verified23552.1)
private def q22xRead11 : Source := (q22xRead10.block 17 0x10cc00000acc00000ecc0acc06cc00000ccc0acc08cc06cc040502cc0000)
private theorem q22xRead11Ok : q22xRead11.Valid 17 Sample.v := (q22xRead10Ok.block (m:=17) (code:=0x10cc00000acc00000ecc0acc06cc00000ccc0acc08cc06cc040502cc0000) (by decide +kernel))
private def q22xRead12 : Source := ((((Grid.page2560.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page8704.discount.append 512 Grid.page11776.discount)).append 2048 ((Grid.page14848.discount.append 512 Grid.page17920.discount).append 1024 (Grid.page6144.discount.append 512 Grid.page24064.discount))).append 4096 (((Grid.page12288.discount.append 512 Grid.page24576.discount).append 1024 (Grid.page48640.discount.append 512 Grid.page49152.discount)).append 2048 Grid.page98304.discount))
private theorem q22xRead12Ok : q22xRead12.Valid 6656 Sample.v := ((((Grid.verified2560.1.append Grid.verified5632.1).append (Grid.verified8704.1.append Grid.verified11776.1)).append ((Grid.verified14848.1.append Grid.verified17920.1).append (Grid.verified6144.1.append Grid.verified24064.1))).append (((Grid.verified12288.1.append Grid.verified24576.1).append (Grid.verified48640.1.append Grid.verified49152.1)).append Grid.verified98304.1))
private def q22xRead13 : Source := (q22xRead12.block 17 0x1800160014cc12000ed210000ecc0ad2073f0c000acd08d206e6049d053f02e100e1)
private theorem q22xRead13Ok : q22xRead13.Valid 17 Sample.v := (q22xRead12Ok.block (m:=17) (code:=0x1800160014cc12000ed210000ecc0ad2073f0c000acd08d206e6049d053f02e100e1) (by decide +kernel))
private def q22xRead14 : Source := (Grid.aux256.phi.append 256 Grid.aux0.phi)
private theorem q22xRead14Ok : q22xRead14.Valid 512 Sample.phi := (Grid.certified256.phi.append Grid.certified0.phi)
private def q22xRead15 : Source := (q22xRead14.block 17 0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e)
private theorem q22xRead15Ok : q22xRead15.Valid 17 Sample.phi := (q22xRead14Ok.block (m:=17) (code:=0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e) (by decide +kernel))
private def q22xRead16 : Source := (Grid.aux256.dphi.append 256 Grid.aux0.dphi)
private theorem q22xRead16Ok : q22xRead16.Valid 512 Sample.dphi := (Grid.certified256.dphi.append Grid.certified0.dphi)
private def q22xRead17 : Source := (q22xRead16.block 17 0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e)
private theorem q22xRead17Ok : q22xRead17.Valid 17 Sample.dphi := (q22xRead16Ok.block (m:=17) (code:=0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e) (by decide +kernel))
private def q22xRead18 : Source := (q22xRead16.block 17 0x101010100350101002f01010035002f01c201010034002f001b006301c2001f001f)
private theorem q22xRead18Ok : q22xRead18.Valid 17 Sample.dphi := (q22xRead16Ok.block (m:=17) (code:=0x101010100350101002f01010035002f01c201010034002f001b006301c2001f001f) (by decide +kernel))
private def q22xRead19 : Source := (((Grid.aux768.phi.pull 2 0x6633).append 2 (Grid.aux256.phi.slice 250 1)).append 3 (Grid.aux768.phi.pull 14 0x6633198cc6633198cc6633198cc6633))
private theorem q22xRead19Ok : q22xRead19.Valid 17 Sample.phi :=
  (((Grid.certified768.phi.short 2 0x6633 (by decide +kernel)).append (Grid.certified256.phi.slice (i:=250) (m:=1) (by decide +kernel))).append (Grid.certified768.phi.short 14 0x6633198cc6633198cc6633198cc6633 (by decide +kernel)))
private def q22xRead20 : Source := (((Grid.aux768.dphi.pull 2 0x6633).append 2 (Grid.aux256.dphi.slice 250 1)).append 3 (Grid.aux768.dphi.pull 14 0x6633198cc6633198cc6633198cc6633))
private theorem q22xRead20Ok : q22xRead20.Valid 17 Sample.dphi :=
  (((Grid.certified768.dphi.short 2 0x6633 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=250) (m:=1) (by decide +kernel))).append (Grid.certified768.dphi.short 14 0x6633198cc6633198cc6633198cc6633 (by decide +kernel)))
private def q22xRead21 : Source := (((Grid.aux768.dphi.pull 2 0x6834).append 2 (Grid.aux256.dphi.slice 251 1)).append 3 (Grid.aux768.dphi.pull 14 0x68341a0d068341a0d068341a0d06834))
private theorem q22xRead21Ok : q22xRead21.Valid 17 Sample.dphi :=
  (((Grid.certified768.dphi.short 2 0x6834 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=251) (m:=1) (by decide +kernel))).append (Grid.certified768.dphi.short 14 0x68341a0d068341a0d068341a0d06834 (by decide +kernel)))
private def q22xRead22 : Source := (Grid.aux256.sinc.append 256 Grid.aux0.sinc)
private theorem q22xRead22Ok : q22xRead22.Valid 512 Sample.sinc := (Grid.certified256.sinc.append Grid.certified0.sinc)
private def q22xRead23 : Source := (q22xRead22.block 17 0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e)
private theorem q22xRead23Ok : q22xRead23.Valid 17 Sample.sinc := (q22xRead22Ok.block (m:=17) (code:=0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e) (by decide +kernel))
private def q22xRead24 : Source := (((Grid.aux768.sinc.pull 2 0x6834).append 2 (Grid.aux256.sinc.slice 251 1)).append 3 (Grid.aux768.sinc.pull 14 0x68341a0d068341a0d068341a0d06834))
private theorem q22xRead24Ok : q22xRead24.Valid 17 Sample.sinc :=
  (((Grid.certified768.sinc.short 2 0x6834 (by decide +kernel)).append (Grid.certified256.sinc.slice (i:=251) (m:=1) (by decide +kernel))).append (Grid.certified768.sinc.short 14 0x68341a0d068341a0d068341a0d06834 (by decide +kernel)))
private def q22xRead25 : Source := (Grid.aux256.th.append 256 Grid.aux0.th)
private theorem q22xRead25Ok : q22xRead25.Valid 512 Sample.th := (Grid.certified256.th.append Grid.certified0.th)
private def q22xRead26 : Source := (q22xRead25.block 17 0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e)
private theorem q22xRead26Ok : q22xRead26.Valid 17 Sample.th := (q22xRead25Ok.block (m:=17) (code:=0x100010000340100002e01000034002e01c101000033002e001a006201c1001e001e) (by decide +kernel))
private def q22xRead27 : Source := (((Grid.aux768.th.pull 2 0x6834).append 2 (Grid.aux256.th.slice 251 1)).append 3 (Grid.aux768.th.pull 14 0x68341a0d068341a0d068341a0d06834))
private theorem q22xRead27Ok : q22xRead27.Valid 17 Sample.th :=
  (((Grid.certified768.th.short 2 0x6834 (by decide +kernel)).append (Grid.certified256.th.slice (i:=251) (m:=1) (by decide +kernel))).append (Grid.certified768.th.short 14 0x68341a0d068341a0d068341a0d06834 (by decide +kernel)))
def q22xInput : Cubes := ⟨⟨⟨packedWord(17,43,288230376151711744,0x180000000000000000000030000000000000000000012000000000180000000001800000000000000000000f00000000018000000000240000000003000000000060000000000600000000000000000000),true⟩,⟨packedWord(17,45,288231200785432576,0x1740000000005a0000000002d0000000000a800000000054000000000120000000001500000000007800000000024000000000060000000000f000000000060000000000240000000000c0000000000600000000001800000000000000000000),true⟩⟩,⟨⟨packedWord(17,0,288230530083339632,0x0),true⟩,⟨packedWord(17,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(17,40,288230376151711744,0x5e5ffffffe5e5ffffffe000000000000000000005e5ffffffe5e5ffffffe3c4fffffff9e27ffffff3c4fffffff80000000008000000000),true⟩,⟨packedWord(17,39,288231055427633151,0x61d8000001c3b000000387600000070ec000000e1d8000001c3b000000387600000070ec000000e1d8000001c3b000000387600000070ec000000e1d8000001c3b000000200000000030ec000000e1d8000001),true⟩⟩,⟨⟨packedWord(17,39,288230376151711744,0x1550f19dc4eaa1e33b8980000000000000000001552e9e0d1eaa5d3c1a3a1bc8aab9343a22f6eb487445edd680000000000000000000),true⟩,⟨packedWord(17,39,288230956290824650,0x78ed03a636f1da074c1be3b272441bc764e4883784a911704f095222e09bc5377059f78a6ee0b3ec2e2b435fd85c5686bfb37d1923bb66fa32477663e23179ab00313e37b600627c6f5fe6fa65138000000000),true⟩⟩⟩
def q22xContract : ContractData := ⟨⟨q22xRead2,q22xRead4⟩,⟨⟨packedWord(17,37,288230376151711744,0x4d000000000000000012e00000000000000004d000000025c0000000c100000000000000004cc00000025c00000011a00000006080000003040000000000000000000000000),true⟩,⟨q22xRead5,q22xRead6⟩⟩,⟨⟨packedWord(17,40,288230376151711744,0xce000000000000000000cc600000000000000000cde0000000cc60000000b1800000000000000000cda0000000cc60000000c710000000b180000000b1800000006e100000000000000000),true⟩,⟨q22xRead8,q22xRead9⟩⟩,⟨packedWord(17,0,288235873709850604,0x0),packedWord(17,0,288238229806195891,0x0)⟩,⟨q22xRead11,q22xRead13⟩,⟨⟨q22xRead15,⟨q22xRead17,q22xRead18⟩⟩,⟨q22xRead19,⟨q22xRead20,q22xRead21⟩⟩⟩,⟨q22xRead23,q22xRead24⟩,⟨q22xRead26,q22xRead27⟩,⟨⟨packedWord(17,36,288231475663339520,0x3000000000000077765400000000000077d00f0095fca130b2fd029f00000000000965a7fd02a0878000baf5f62b36d1c50e4329defe8ff8d295cea000000000),packedWord(17,39,288231475663339520,0x26721ac00000000000f33e2138000000000000304568440799f109c148a22432d000000000000d87995c40799f109c045068f25d291444865a45b7c91faffddf17abd0000000000)⟩,⟨packedWord(17,41,288232576004593363,0x7fce8ce91c3fe746748e257af1f8810ff9d19d238714c862f513fe746748e23c07b40c10e2990c5ea200000000003fe746748e215050a0570e2990c5ea249d112c29a000000000002695a2685a57003355d07fce8ce91c),packedWord(17,42,288233963058205149,0x3e16dff91d7f85ac7d17947197d321f6f73a21cd3546e3bb0ddcde2ad5146bc06f07eb1d8b1963727a46431caa6d8f4a4f68054f1066309546c016566a3c4783df0ae4ed00000000000005a9ee77eda0156fc66497a8d479088)⟩,⟨packedWord(17,40,288231475663339520,0x9e60019e6200000000000000000000),packedWord(17,42,288231475663339520,0x1a8e4bcd77f00000000001b66bd33e1c00000000001a8e4bcd77f6d9af4cf8733e9b74fdaf00000000001ab1c84c0da6d9af4cf871e7abc18b252798006798f3e9b74fdaf400000000010000000000)⟩,⟨packedWord(17,40,288230376151711744,0xed67dd5db70000000000edd844ca160000000000ed6d2e77b6edd844ca16f6bea5bce30000000000ed80acc0f0edd844ca16ef658a60eff6bea5bce3f55a70d00700000000000000000000),true⟩,⟨packedWord(17,38,288230987189200476,0x26c0470d9d9b011c36766b55d62f19b011c36766b5c920279b011c36766b55d62f19ad724809e6bbfdd3d19b011c36766b56f7d6e9ad724809e6b720f9559ac77477f40000000009adb78577a6b6de15de),true⟩⟩⟩
theorem q22xContractValid : q22xContract.Valid 17 := ⟨⟨q22xRead2Ok,q22xRead4Ok⟩,⟨q22xRead5Ok,q22xRead6Ok⟩,⟨q22xRead8Ok,q22xRead9Ok⟩,⟨q22xRead11Ok,q22xRead13Ok⟩,⟨⟨q22xRead15Ok,⟨q22xRead17Ok,q22xRead18Ok⟩⟩,⟨q22xRead19Ok,⟨q22xRead20Ok,q22xRead21Ok⟩⟩⟩,⟨q22xRead23Ok,q22xRead24Ok⟩,⟨q22xRead26Ok,q22xRead27Ok⟩⟩
def q22xLeft : Cubes := ⟨⟨⟨packedWord(17,43,288230376151711744,0x180000000000000000000030000000000000000000012000000000180000000001800000000000000000000f00000000018000000000240000000003000000000060000000000600000000000000000000),true⟩,⟨packedWord(17,44,288230788468572160,0xba0000000005a0000000008a0000000002a00000000042000000000120000000004e000000000360000000001e000000000060000000003c000000000300000000002400000000018000000000180000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(17,0,288230530083339632,0x0),true⟩,⟨packedWord(17,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(17,40,288230376151711744,0x603ffffffe00000000005e5ffffffe0000000000603ffffffe5e5ffffffe3c4fffffff00000000005feffffffe5e5ffffffe581ffffffe9e27ffffff3c4fffffff80000000008000000000),true⟩,⟨packedWord(17,39,288231055427633151,0x61d8000001c3b000000387600000070ec000000e1d8000001c3b000000387600000070ec000000e1d8000001c3b000000387600000070ec000000e1d8000001c3b000000200000000030ec000000e1d8000001),true⟩⟩,⟨⟨packedWord(17,39,288230376151711744,0x172c27f690c0000000005543c6771300000000016e77780882aa5d3c1a3a1bc8aab930000000001677c088e0aaab7dd55ec87bf3c83f44d041c1d102a1bdabf4105fafed0045539a96b),true⟩,⟨packedWord(17,40,288230918782611356,0x81a8ad903b81a8467b347844e4722b81063b013277d087ab9574e9d52d8d77a2d8f829759af0331c6ef9cd01c848899eb4557574ddd3e1726db7ef846c4cba43575bed168d2960bd33dbeb3fcdf4ca270000000000),true⟩⟩⟩
def q22xRight : Cubes := ⟨⟨⟨packedWord(17,44,288230788468572160,0xba0000000005a0000000008a0000000002a00000000042000000000120000000004e000000000360000000001e000000000060000000003c000000000300000000002400000000018000000000180000000000c00000000000000000000),true⟩,⟨packedWord(17,45,288231200785432576,0x1740000000005a0000000002d0000000000a800000000054000000000120000000001500000000007800000000024000000000060000000000f000000000060000000000240000000000c0000000000600000000001800000000000000000000),true⟩⟩,⟨⟨packedWord(17,0,288230530083339632,0x0),true⟩,⟨packedWord(17,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(17,40,288230376151711744,0x603ffffffe00000000005e5ffffffe0000000000603ffffffe5e5ffffffe3c4fffffff00000000005feffffffe5e5ffffffe581ffffffe9e27ffffff3c4fffffff80000000008000000000),true⟩,⟨packedWord(17,39,288231055427633151,0x61d8000001c3b000000387600000070ec000000e1d8000001c3b000000387600000070ec000000e1d8000001c3b000000387600000070ec000000e1d8000001c3b000000200000000030ec000000e1d8000001),true⟩⟩,⟨⟨packedWord(17,39,288230376151711744,0x172c27f690c0000000005543c6771300000000016e77780882aa5d3c1a3a1bc8aab930000000001677c088e0aaab7dd55ec87bf3c83f44d041c1d102a1bdabf4105fafed0045539a96b),true⟩,⟨packedWord(17,40,288230918782611356,0x81a8ad903b81a8467b347844e4722b81063b013277d087ab9574e9d52d8d77a2d8f829759af0331c6ef9cd01c848899eb4557574ddd3e1726db7ef846c4cba43575bed168d2960bd33dbeb3fcdf4ca270000000000),true⟩⟩⟩
theorem q22xCheck : Quick.ContractData.branchTo q22xContract 17 .small q22xInput .r ⟨packedWord(17,40,288230796387418113,0x9e27ffffff9e27ffffff3de80000019e27ffffff3fc80000019e27ffffff3de80000013fc800000161d80000009e27ffffff3e380000013fc8000001460800000100000000001875ffffff1e27ffffff1e27ffffff),true⟩ ⟨packedWord(17,36,288230448511940223,0x862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c862f8af8c000000000862f8af8c862f8af8c),true⟩ q22xLeft q22xRight = true := by decide +kernel
theorem q22xDone : Links .small 17 q22xInput q22xLeft q22xRight := Links.quick q22xContractValid q22xCheck
end FreeOrder.FullInfo.Packed.GenMidTenSmall
