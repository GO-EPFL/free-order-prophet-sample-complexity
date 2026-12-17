import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q191xRead1 : Source := (((Grid.page9728.discount.append 512 Grid.page11264.discount).append 1024 (Grid.page10240.discount.append 512 Grid.page10752.discount)).append 2048 ((Grid.page13824.discount.append 512 Grid.page12288.discount).append 1024 Grid.page12800.discount))
private theorem q191xRead1Ok : q191xRead1.Valid 3584 Sample.v := (((Grid.verified9728.1.append Grid.verified11264.1).append (Grid.verified10240.1.append Grid.verified10752.1)).append ((Grid.verified13824.1.append Grid.verified12288.1).append Grid.verified12800.1))
private def q191xRead2 : Source := (q191xRead1.block 12 0xa000d000a000300080008000800030006000480030001c0)
private theorem q191xRead2Ok : q191xRead2.Valid 12 Sample.v := (q191xRead1Ok.block (m:=12) (code:=0xa000d000a000300080008000800030006000480030001c0) (by decide +kernel))
private def q191xRead3 : Source := (((Grid.page10240.discount.append 512 Grid.page12288.discount).append 1024 (Grid.page10752.discount.append 512 Grid.page11264.discount)).append 2048 ((Grid.page13824.discount.append 512 Grid.page14336.discount).append 1024 Grid.page12800.discount))
private theorem q191xRead3Ok : q191xRead3.Valid 3584 Sample.v := (((Grid.verified10240.1.append Grid.verified12288.1).append (Grid.verified10752.1.append Grid.verified11264.1)).append ((Grid.verified13824.1.append Grid.verified14336.1).append Grid.verified12800.1))
private def q191xRead4 : Source := (q191xRead3.block 12 0xd0008000d0002000b000b00098002000700040002000080)
private theorem q191xRead4Ok : q191xRead4.Valid 12 Sample.v := (q191xRead3Ok.block (m:=12) (code:=0xd0008000d0002000b000b00098002000700040002000080) (by decide +kernel))
private def q191xRead5 : Source := (Grid.page0.discount.pull 12 0x38200e0408024120b008000804)
private theorem q191xRead5Ok : q191xRead5.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x38200e0408024120b008000804)
private def q191xRead6 : Source := (Grid.page0.discount.pull 12 0x4024100508828140c010040a05)
private theorem q191xRead6Ok : q191xRead6.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x4024100508828140c010040a05)
private def q191xRead7 : Source := ((Grid.page7680.discount.append 512 Grid.page8704.discount).append 1024 (Grid.page8192.discount.append 512 Grid.page9216.discount))
private theorem q191xRead7Ok : q191xRead7.Valid 2048 Sample.v := ((Grid.verified7680.1.append Grid.verified8704.1).append (Grid.verified8192.1.append Grid.verified9216.1))
private def q191xRead8 : Source := (q191xRead7.block 12 0x5e1025205e1054702a306b402a30547047b01fe02fd01ba)
private theorem q191xRead8Ok : q191xRead8.Valid 12 Sample.v := (q191xRead7Ok.block (m:=12) (code:=0x5e1025205e1054702a306b402a30547047b01fe02fd01ba) (by decide +kernel))
private def q191xRead9 : Source := (q191xRead7.block 12 0x5e2025305e2054802a406b502a40548047c01ff02fe01bb)
private theorem q191xRead9Ok : q191xRead9.Valid 12 Sample.v := (q191xRead7Ok.block (m:=12) (code:=0x5e2025305e2054802a406b502a40548047c01ff02fe01bb) (by decide +kernel))
private def q191xRead10 : Source := (((Grid.page9728.discount.append 512 Grid.page11264.discount).append 1024 (Grid.page10240.discount.append 512 Grid.page13312.discount)).append 2048 (Grid.page11776.discount.append 512 Grid.page12800.discount))
private theorem q191xRead10Ok : q191xRead10.Valid 3072 Sample.v := (((Grid.verified9728.1.append Grid.verified11264.1).append (Grid.verified10240.1.append Grid.verified13312.1)).append (Grid.verified11776.1.append Grid.verified12800.1))
private def q191xRead11 : Source := (q191xRead10.block 12 0x93e0a8609860286073e076f0762023e05860406026f00fe)
private theorem q191xRead11Ok : q191xRead11.Valid 12 Sample.v := (q191xRead10Ok.block (m:=12) (code:=0x93e0a8609860286073e076f0762023e05860406026f00fe) (by decide +kernel))
private def q191xRead12 : Source := (((Grid.page10240.discount.append 512 Grid.page11776.discount).append 1024 (Grid.page11264.discount.append 512 Grid.page13824.discount)).append 2048 ((Grid.page14336.discount.append 512 Grid.page12800.discount).append 1024 Grid.page13312.discount))
private theorem q191xRead12Ok : q191xRead12.Valid 3584 Sample.v := (((Grid.verified10240.1.append Grid.verified11776.1).append (Grid.verified11264.1.append Grid.verified13824.1)).append ((Grid.verified14336.1.append Grid.verified12800.1).append Grid.verified13312.1))
private def q191xRead13 : Source := (q191xRead12.block 12 0xac30dd50ad503d5088a08b1074303a504d501cc03c30025)
private theorem q191xRead13Ok : q191xRead13.Valid 12 Sample.v := (q191xRead12Ok.block (m:=12) (code:=0xac30dd50ad503d5088a08b1074303a504d501cc03c30025) (by decide +kernel))
private def q191xRead14 : Source := (Grid.aux0.phi.pull 12 0x1e0a8542a3a938785a150cc785a)
private theorem q191xRead14Ok : q191xRead14.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0x1e0a8542a3a938785a150cc785a (by decide +kernel))
private def q191xRead15 : Source := (Grid.aux0.dphi.pull 12 0x1e0a8542a3a938785a150cc785a)
private theorem q191xRead15Ok : q191xRead15.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x1e0a8542a3a938785a150cc785a (by decide +kernel))
private def q191xRead16 : Source := (Grid.aux0.dphi.pull 12 0x1e8ac562b3b13c7a5b158d07a5b)
private theorem q191xRead16Ok : q191xRead16.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x1e8ac562b3b13c7a5b158d07a5b (by decide +kernel))
private def q191xRead17 : Source := (Grid.aux0.phi.pull 12 0x609e4f27960a413ac13c9e520c1)
private theorem q191xRead17Ok : q191xRead17.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0x609e4f27960a413ac13c9e520c1 (by decide +kernel))
private def q191xRead18 : Source := (Grid.aux0.dphi.pull 12 0x609e4f27960a413ac13c9e520c1)
private theorem q191xRead18Ok : q191xRead18.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x609e4f27960a413ac13c9e520c1 (by decide +kernel))
private def q191xRead19 : Source := (Grid.aux0.dphi.pull 12 0x611e8f47a612453cc23d1e922c2)
private theorem q191xRead19Ok : q191xRead19.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x611e8f47a612453cc23d1e922c2 (by decide +kernel))
private def q191xRead20 : Source := (Grid.aux0.sinc.pull 12 0x1e0a8542a3a938785a150cc785a)
private theorem q191xRead20Ok : q191xRead20.Valid 12 Sample.sinc :=
  (Grid.certified0.sinc.short 12 0x1e0a8542a3a938785a150cc785a (by decide +kernel))
private def q191xRead21 : Source := (Grid.aux0.sinc.pull 12 0x611e8f47a612453cc23d1e922c2)
private theorem q191xRead21Ok : q191xRead21.Valid 12 Sample.sinc :=
  (Grid.certified0.sinc.short 12 0x611e8f47a612453cc23d1e922c2 (by decide +kernel))
private def q191xRead22 : Source := (Grid.aux0.th.pull 12 0x1e0a8542a3a938785a150cc785a)
private theorem q191xRead22Ok : q191xRead22.Valid 12 Sample.th :=
  (Grid.certified0.th.short 12 0x1e0a8542a3a938785a150cc785a (by decide +kernel))
private def q191xRead23 : Source := (Grid.aux0.th.pull 12 0x611e8f47a612453cc23d1e922c2)
private theorem q191xRead23Ok : q191xRead23.Valid 12 Sample.th :=
  (Grid.certified0.th.short 12 0x611e8f47a612453cc23d1e922c2 (by decide +kernel))
private def q191xRead24 : Source := (((Grid.page10240.discount.append 512 Grid.page11776.discount).append 1024 (Grid.page10752.discount.append 512 Grid.page13824.discount)).append 2048 (Grid.page12288.discount.append 512 Grid.page13312.discount))
private theorem q191xRead24Ok : q191xRead24.Valid 3072 Sample.v := (((Grid.verified10240.1.append Grid.verified11776.1).append (Grid.verified10752.1.append Grid.verified13824.1)).append (Grid.verified12288.1.append Grid.verified13312.1))
private def q191xRead25 : Source := (q191xRead24.block 12 0x9800a80098002800780078006c002800580014002800020)
private theorem q191xRead25Ok : q191xRead25.Valid 12 Sample.v := (q191xRead24Ok.block (m:=12) (code:=0x9800a80098002800780078006c002800580014002800020) (by decide +kernel))
private def q191xRead26 : Source := (Grid.aux0.phi.pull 12 0x3a9349a4d4c9b4d08926950c489)
private theorem q191xRead26Ok : q191xRead26.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0x3a9349a4d4c9b4d08926950c489 (by decide +kernel))
private def q191xRead27 : Source := (Grid.aux0.dphi.pull 12 0x3a9349a4d4c9b4d08926950c489)
private theorem q191xRead27Ok : q191xRead27.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x3a9349a4d4c9b4d08926950c489 (by decide +kernel))
private def q191xRead28 : Source := (Grid.aux0.dphi.pull 12 0x3b1389c4e4d1b8d28a27154c68a)
private theorem q191xRead28Ok : q191xRead28.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x3b1389c4e4d1b8d28a27154c68a (by decide +kernel))
private def q191xRead29 : Source := (((Grid.page9728.price.append 512 Grid.page11264.price).append 1024 (Grid.page10240.price.append 512 Grid.page10752.price)).append 2048 ((Grid.page13824.price.append 512 Grid.page12288.price).append 1024 Grid.page12800.price))
private theorem q191xRead29Ok : q191xRead29.Valid 3584 Sample.U := (((Grid.verified9728.2.append Grid.verified11264.2).append (Grid.verified10240.2.append Grid.verified10752.2)).append ((Grid.verified13824.2.append Grid.verified12288.2).append Grid.verified12800.2))
private def q191xRead30 : Source := (q191xRead29.block 12 0xa000d000a000300080008000800030006000480030001c0)
private theorem q191xRead30Ok : q191xRead30.Valid 12 Sample.U := (q191xRead29Ok.block (m:=12) (code:=0xa000d000a000300080008000800030006000480030001c0) (by decide +kernel))
private def q191xRead31 : Source := (((Grid.page10240.price.append 512 Grid.page12288.price).append 1024 (Grid.page10752.price.append 512 Grid.page11264.price)).append 2048 ((Grid.page13824.price.append 512 Grid.page14336.price).append 1024 Grid.page12800.price))
private theorem q191xRead31Ok : q191xRead31.Valid 3584 Sample.U := (((Grid.verified10240.2.append Grid.verified12288.2).append (Grid.verified10752.2.append Grid.verified11264.2)).append ((Grid.verified13824.2.append Grid.verified14336.2).append Grid.verified12800.2))
private def q191xRead32 : Source := (q191xRead31.block 12 0xd0108010d0102010b010b01098102010701040102010081)
private theorem q191xRead32Ok : q191xRead32.Valid 12 Sample.U := (q191xRead31Ok.block (m:=12) (code:=0xd0108010d0102010b010b01098102010701040102010081) (by decide +kernel))
private def q191xRead33 : Source := (((Grid.page10240.price.append 512 Grid.page11776.price).append 1024 (Grid.page10752.price.append 512 Grid.page13824.price)).append 2048 (Grid.page12288.price.append 512 Grid.page13312.price))
private theorem q191xRead33Ok : q191xRead33.Valid 3072 Sample.U := (((Grid.verified10240.2.append Grid.verified11776.2).append (Grid.verified10752.2.append Grid.verified13824.2)).append (Grid.verified12288.2.append Grid.verified13312.2))
private def q191xRead34 : Source := (q191xRead33.block 12 0x9800a80098002800780078006c002800580014002800020)
private theorem q191xRead34Ok : q191xRead34.Valid 12 Sample.U := (q191xRead33Ok.block (m:=12) (code:=0x9800a80098002800780078006c002800580014002800020) (by decide +kernel))
private def q191xRead35 : Source := (q191xRead33.block 12 0x9810a81098102810781078106c102810581014102810021)
private theorem q191xRead35Ok : q191xRead35.Valid 12 Sample.U := (q191xRead33Ok.block (m:=12) (code:=0x9810a81098102810781078106c102810581014102810021) (by decide +kernel))
private def q191xRead36 : Source := (Grid.page0.discount.pull 12 0x2c974b25530924be4f259247240)
private theorem q191xRead36Ok : q191xRead36.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x2c974b25530924be4f259247240)
private def q191xRead37 : Source := (Grid.page0.discount.pull 12 0xa8542a15108582c200a8442a1a)
private theorem q191xRead37Ok : q191xRead37.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0xa8542a15108582c200a8442a1a)
private def q191xRead38 : Source := (Grid.aux0.psi.pull 12 0x3a9349a4d4c9b4d08926950c489)
private theorem q191xRead38Ok : q191xRead38.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0x3a9349a4d4c9b4d08926950c489 (by decide +kernel))
private def q191xRead39 : Source := (Grid.aux0.psi.pull 12 0x3b1389c4e4d1b8d28a27154c68a)
private theorem q191xRead39Ok : q191xRead39.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0x3b1389c4e4d1b8d28a27154c68a (by decide +kernel))
private def q191xRead40 : Source := (Grid.aux0.psi.pull 12 0x1e0a8542a3a938785a150cc785a)
private theorem q191xRead40Ok : q191xRead40.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0x1e0a8542a3a938785a150cc785a (by decide +kernel))
private def q191xRead41 : Source := (Grid.aux0.psi.pull 12 0x611e8f47a612453cc23d1e922c2)
private theorem q191xRead41Ok : q191xRead41.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0x611e8f47a612453cc23d1e922c2 (by decide +kernel))
def q191xInput : Cubes := ⟨⟨⟨packedWord(12,40,288233107750912000,0x8400000000b40000000084000000005400000000e400000000e400000000e400000000540000000024000000000c0000000054000000000000000000),true⟩,⟨packedWord(12,41,288233159290519552,0x54000000003600000000150000000007800000000840000000042000000001e0000000007800000000240000000006000000000f0000000000000000000),true⟩⟩,⟨⟨packedWord(12,32,288230382748781510,0xc49ba5e40000000000000000c49ba5e4000000000000000000000000c49ba5e4),true⟩,⟨packedWord(12,32,288230386047316394,0xc49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e400000000c49ba5e4c49ba5e4c49ba5e4c49ba5e400000000c49ba5e4),true⟩⟩,⟨⟨packedWord(12,41,288232280902598656,0x5dbe0000000000000000000000000000000000000bb7c0000005dbe000000176f8000000bb7c0000000000000000176f800000176f8000000bb7c000000),true⟩,⟨packedWord(12,41,288233086141857792,0xbb7c0000000000000000000000000000000000000bb7c0000005dbe000000176f800000176f8000000000000000000000000002edf000000176f8000000),true⟩⟩,⟨⟨packedWord(12,38,288231200785432576,0x800000000200000000080000000020000000008000000002000000000800000000200000000080000000000000000008000000000000000000),true⟩,⟨packedWord(12,38,288231338224386048,0x800000000200000000080000000020000000008000000002000000000800000000100000000040000000020000000002000000000000000000),true⟩⟩⟩
def q191xLeaf : LeafData := ⟨⟨⟨q191xRead2,q191xRead4⟩,⟨⟨packedWord(12,33,288230376151711744,0x38000000200000000e0000000400000008000000024000000120000000b0000000080000000000000008000000040000000),true⟩,⟨q191xRead5,q191xRead6⟩⟩,⟨⟨packedWord(12,39,288232556384485376,0x44e0000000a60000000113800000018d00000005d200000013e8000000174800000018d000000018200000001100000001a180000000000000000),true⟩,⟨q191xRead8,q191xRead9⟩⟩,⟨packedWord(12,45,288322002120688299,0x6f1c71c7640400000000000000000000000000000000000000000000378e38e3b20200000000000),packedWord(12,46,288352544110353325,0xde38e38f58b378e38e3d62cde38e38f58b378e38e3d62c00000000000378e38e3d62cde38e38f58b000000000000de38e38f58b378e38e3d62cde38e38f58b000000000000)⟩,⟨q191xRead11,q191xRead13⟩,⟨⟨q191xRead14,⟨q191xRead15,q191xRead16⟩⟩,⟨q191xRead17,⟨q191xRead18,q191xRead19⟩⟩⟩,⟨q191xRead20,q191xRead21⟩,⟨q191xRead22,q191xRead23⟩,⟨⟨packedWord(12,33,288231476583527670,0x1e2d634705e5f29b876b08e926f6ee5ad00881619000000000157c74607369116e5daf3e7f4aeedcfc8e1cf374d7daee6a9),packedWord(12,33,288231477046829042,0x3044e413090d10988b4ad718ea94387f300fc232400000000000fe685cb24e570f8e3818db5a2769e2558699b97a60b3b32)⟩,⟨packedWord(12,46,288272521229755800,0x53500d4e0841adc7442bb60559106be15c0ee1c6ab4f107e25fbc5720f62fd074cd607cffa75d4a40eafa59558d01c9d37460026b0dc4e41b937fec26c951c00000000000),packedWord(12,47,288286884468254666,0x394f2d777dd674f4cdb185d4e55d7ab61999bfdbdae5bdc05616028bd9476c6507255fcebd9363bd0381899be598f8365c53cd86799f8724284284dfc9d3154e4800000000000)⟩,⟨packedWord(12,38,288230655965295302,0x26b76cef5f9addb3bd7e6b76cef5f00000000000000000003bb1ffa78c0000000009addb3bd7e6b76cef5f0000000000000000000),packedWord(12,39,288230720062643370,0x2f95da0af90ecf112f261d9e225e4c3b3c44bc900000000000000000000be57682be17caed057c8767889792a7aa7e2a00be57682be17caed057c)⟩,⟨packedWord(12,40,288230376151711744,0xff944449fbff7639756fff912e33e6ffb875fbc1ff026f0241ff6430cb08ff647029f8ff5a16b7a9fff1bd75aa0000000000ffb9ecc3d2ffd30e31c7),true⟩,⟨packedWord(12,39,288231596730919203,0x9547ac6c3400009adb9c000135b73800026b6e79543120d212a8d1493713bd3dd4ef4aa2cf68d500004d6dce0000000002551eb1b0d4aa2cf68d5),true⟩⟩⟩,⟨⟨q191xRead25,(some ⟨⟨q191xRead26,⟨q191xRead27,q191xRead28⟩⟩,⟨q191xRead15,q191xRead19⟩,⟨⟨q191xRead14,⟨q191xRead15,q191xRead16⟩⟩,⟨q191xRead17,⟨q191xRead18,q191xRead19⟩⟩⟩⟩)⟩,⟨⟨q191xRead30,q191xRead32⟩,⟨q191xRead34,q191xRead35⟩,q191xRead36,q191xRead37,⟨packedWord(12,36,288231507764729266,0x38c0e906619894842038c0e90665f069913d0000000000000000000c21b048c5f069913d8e1cfd55ac84c76a415f069913dea74cd0dc),packedWord(12,36,288231514619569227,0x457d510b61f37a0df1457d510b67493b57120000000000000000000000000007493b5712aec32ee97d0eb856a87493b5712e374d7d24)⟩,⟨packedWord(12,39,288232115862983803,0x88ea0541af72b72c028a23a81506babb65d7522e83e3ec92dd07c7d925ba0f8fb24b2bb65d75222572faa6be18ec46c6395db2eba910000000000),packedWord(12,39,288232115863534341,0x88ea0b6a5772b73d254223a82da95abb65f5e55e83e49ccb3d07c939967a0f92732cabb65f5e552572fc3d9418ec47d0e55db2faf2a8000000000)⟩,⟨packedWord(12,40,288232142623843204,0x5672b962356de40dc6a85672b962353e39f0ffa68454c0fd798454c0fd79793facbce13e39f0ffa6257b4bcef00c7e6ba6203e39f0ffa60000000000),packedWord(12,40,288232142624410809,0x5672bd68386de41305c05672bd68383e39f3d14f8454c775c28454c775c2793fb298d83e39f3d14f257b4d75770c7e6c2ee03e39f3d14f0000000000)⟩⟩,⟨⟨packedWord(12,38,288230655965295302,0x26b76cef5f9addb3bd7e6b76cef5f00000000000000000003bb1ffa78c0000000009addb3bd7e6b76cef5f0000000000000000000),packedWord(12,39,288230720062643370,0x2f95da0af90ecf112f261d9e225e4c3b3c44bc900000000000000000000be57682be17caed057c8767889792a7aa7e2a00be57682be17caed057c),packedWord(12,38,288230684720472023,0x20ea3af34b2252e4752c894b91d4b2252e475200000000000000000004a5858774483a8ebcd2c894b91d4a85b2cd63920ea3af34883a8ebcd2),packedWord(12,38,288230684720472024,0x20ea3af34b2252e4752c894b91d4b2252e475200000000000000000004a5858774483a8ebcd2c894b91d4a85b2cd63920ea3af34883a8ebcd2)⟩,⟨packedWord(12,35,288231426152324304,0x10b1bb77c616376ef8c2c6eddf1000000000b2249400d08d8fa01000000000858ddbbe30b1bb77c564492801800000000),packedWord(12,35,288231444911131009,0x6dbdc260921b29027e4365204fc86ca409f00000000095df78ae9b6f7098219ac53f4a90d94813efe838a40db6f7098219ac53f4a),packedWord(12,35,288231436009542172,0x42526eec91f2e6281e3e5cc503c7cb98a07000000000a46e432696fa68ed18eb00a4a88f973140f0537910b59e7584680eb00a4a8),packedWord(12,35,288231436009542173,0x42526eec91f2e6281e3e5cc503c7cb98a07000000000a46e432696fa68ed18eb00a4a88f973140f0537910b59e7584680eb00a4a8)⟩,⟨packedWord(12,38,288231109029542240,0x69ebe7e30228ca57b4269ebe7e30118db1550ca70779d8aa9c1de762aa70779d8a918db1550c1f39141be82a56016854636c55430000000000),packedWord(12,38,288231120394026853,0x7f9d1580fe71c7e587b7f9d1580fd7d599dfecb5ede46572d7b79195ca9989902c57d599dfec3ba144f704528e4f06f5f56677fb0000000000),packedWord(12,38,288231114734655020,0x752dcc63c24ee84f191752dcc63c14cb5cb938aedde559eabb779567aa8651b25cd4cb5cb9382dccedd3b43eb8fb59a532d72e4e0000000000),packedWord(12,38,288231114734655021,0x752dcc63c24ee84f191752dcc63c14cb5cb938aedde559eabb779567aa8651b25cd4cb5cb9382dccedd3b43eb8fb59a532d72e4e0000000000)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,38,288231204329352602,0x5525d5ca3a7895430c98cc6f9693de2af9f93b8355409d820d550276097b8f2ef7ce4c376a0d61917b36e1534890c5a3930dda834000000000),packedWord(12,37,288231295405070265,0x92a658ea9ee931d1e931c5d243a55a49cc8daa575d7598d2baebacc6f6d21ba3edfd3549098ec4c11a320c0f4e915bfa6a9212000000000),packedWord(12,38,288231248509798362,0x51ee8bfb5a22cae579b7a9a0c7f95a89517c156d3b3ddfb1b4ecf77ec7ce94066a0ecb60c311570ce6dba0f17b056ba3b2d830c44000000000),packedWord(12,38,288231248509798363,0x51ee8bfb5a22cae579b7a9a0c7f95a89517c156d3b3ddfb1b4ecf77ec7ce94066a0ecb60c311570ce6dba0f17b056ba3b2d830c44000000000)⟩⟩,⟨packedWord(12,39,288232115862983803,0x88ea0541af72b72c028a23a81506babb65d7522e83e3ec92dd07c7d925ba0f8fb24b2bb65d75222572faa6be18ec46c6395db2eba910000000000),packedWord(12,40,288232142624410809,0x5672bd68386de41305c05672bd68383e39f3d14f8454c775c28454c775c2793fb298d83e39f3d14f257b4d75770c7e6c2ee03e39f3d14f0000000000),packedWord(12,39,288232129235840193,0x9b12b16531959882149e6c4ac594c3504fdf324f8bb60bbe5f176c177cbb5c293a6b3504fdf324383c01e5042570e8ac75a827ef9920000000000),packedWord(12,39,288232129235840194,0x9b12b16531959882149e6c4ac594c3504fdf324f8bb60bbe5f176c177cbb5c293a6b3504fdf324383c01e5042570e8ac75a827ef9920000000000)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨⟨packedWord(12,45,288322002120688299,0x6f1c71c7640400000000000000000000000000000000000000000000378e38e3b20200000000000),packedWord(12,46,288352544110353325,0xde38e38f58b378e38e3d62cde38e38f58b378e38e3d62c00000000000378e38e3d62cde38e38f58b000000000000de38e38f58b378e38e3d62cde38e38f58b000000000000),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q191xRead38,q191xRead39⟩,⟨q191xRead15,q191xRead19⟩,⟨⟨q191xRead14,⟨q191xRead15,q191xRead16⟩⟩,⟨q191xRead17,⟨q191xRead18,q191xRead19⟩⟩⟩,⟨q191xRead40,q191xRead41⟩,⟨packedWord(12,34,288231449944236869,0x238963f758e258fdd638963f750000000017cf7bef846f7ca24c000000008e258fdd638963f755f3defbe000000000),packedWord(12,34,288231459920682926,0x71bc98de256549c2595952709656549c2500000000137c6285a71bc98de0d625d4799595270960e9cbfea71bc98de0d625d479)⟩⟩,⟨packedWord(12,39,288232101940413759,0x86bbd67c79739e9aa1622484d85beabbadd7c7ee6cbf35dc7d08c50fb83a5c29c8f8aa88c25882255d5b3df61c9ffebf955ab3c0a900000000000),packedWord(12,40,288232137687199689,0x594ec2f60e70b04144365952324fa24128c20e3f85e5036cb0866fee3fd27a30ab1be040705646ee2874fe8f050d77bfcee340e26dfb7c0000000000),packedWord(12,39,288232119630595666,0x9bd0756f8599cdffe3927465c0ba73601aff869f8b352c709f3fc27de87bb41f50e4b508322edd3a2f4b57d228e7792519ad5a1843b0000000000),packedWord(12,39,288232119630595667,0x9bd0756f8599cdffe3927465c0ba73601aff869f8b352c709f3fc27de87bb41f50e4b508322edd3a2f4b57d228e7792519ad5a1843b0000000000)⟩⟩)⟩
theorem q191xLeafValid : q191xLeaf.Valid 12 := ⟨⟨⟨q191xRead2Ok,q191xRead4Ok⟩,⟨q191xRead5Ok,q191xRead6Ok⟩,⟨q191xRead8Ok,q191xRead9Ok⟩,⟨q191xRead11Ok,q191xRead13Ok⟩,⟨⟨q191xRead14Ok,⟨q191xRead15Ok,q191xRead16Ok⟩⟩,⟨q191xRead17Ok,⟨q191xRead18Ok,q191xRead19Ok⟩⟩⟩,⟨q191xRead20Ok,q191xRead21Ok⟩,⟨q191xRead22Ok,q191xRead23Ok⟩⟩,⟨⟨q191xRead25Ok,(by intro t ht; cases ht; exact ⟨⟨q191xRead26Ok,⟨q191xRead27Ok,q191xRead28Ok⟩⟩,⟨q191xRead15Ok,q191xRead19Ok⟩,⟨⟨q191xRead14Ok,⟨q191xRead15Ok,q191xRead16Ok⟩⟩,⟨q191xRead17Ok,⟨q191xRead18Ok,q191xRead19Ok⟩⟩⟩⟩)⟩,⟨⟨q191xRead30Ok,q191xRead32Ok⟩,⟨q191xRead34Ok,q191xRead35Ok⟩,q191xRead36Ok,q191xRead37Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q191xRead38Ok,q191xRead39Ok⟩,⟨q191xRead15Ok,q191xRead19Ok⟩,⟨⟨q191xRead14Ok,⟨q191xRead15Ok,q191xRead16Ok⟩⟩,⟨q191xRead17Ok,⟨q191xRead18Ok,q191xRead19Ok⟩⟩⟩,⟨q191xRead40Ok,q191xRead41Ok⟩⟩)⟩
theorem q191xCheck : Mixed.Crossing.direct q191xLeaf 12 pMiddleOne .long q191xInput = true := by decide +kernel
theorem q191xDone  : Solved pMiddleOne .long 1 12 q191xInput := Mixed.Crossing.direct_sound q191xLeafValid q191xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
