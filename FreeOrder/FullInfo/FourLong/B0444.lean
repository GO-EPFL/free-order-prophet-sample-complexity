import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q444xRead1 : Source := (((Grid.page11264.discount.pull 2 0x38100).append 2 (Grid.page11776.discount.pull 3 0x5028080)).append 5 ((Grid.page12288.discount.pull 3 0x30000).append 3 (Grid.page13824.discount.slice 0 1)))
private theorem q444xRead1Ok : q444xRead1.Valid 9 Sample.v :=
  (((Grid.verified11264.1.pullFull 2 0x38100).append (Grid.verified11776.1.pullFull 3 0x5028080)).append ((Grid.verified12288.1.pullFull 3 0x30000).append (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q444xRead2 : Source := (((Grid.page11264.discount.append 512 Grid.page11776.discount).append 1024 (Grid.page12288.discount.append 512 Grid.page12800.discount)).append 2048 Grid.page14336.discount)
private theorem q444xRead2Ok : q444xRead2.Valid 2560 Sample.v := (((Grid.verified11264.1.append Grid.verified11776.1).append (Grid.verified12288.1.append Grid.verified12800.1)).append Grid.verified14336.1)
private def q444xRead3 : Source := (q444xRead2.block 9 0x900058007000580040004000340028001c0)
private theorem q444xRead3Ok : q444xRead3.Valid 9 Sample.v := (q444xRead2Ok.block (m:=9) (code:=0x900058007000580040004000340028001c0) (by decide +kernel))
private def q444xRead4 : Source := (Grid.page0.discount.pull 9 0x3b1c8e872381c0e06e36)
private theorem q444xRead4Ok : q444xRead4.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x3b1c8e872381c0e06e36)
private def q444xRead5 : Source := (Grid.page0.discount.pull 9 0x3c1d0ec74391c8e47037)
private theorem q444xRead5Ok : q444xRead5.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x3c1d0ec74391c8e47037)
private def q444xRead6 : Source := (Grid.page6144.discount.pull 9 0x124733e9ccdb6db3d84b3)
private theorem q444xRead6Ok : q444xRead6.Valid 9 Sample.v :=
  (Grid.verified6144.1.pullFull 9 0x124733e9ccdb6db3d84b3)
private def q444xRead7 : Source := (Grid.page6144.discount.pull 9 0x12573bedcedc6e34186b4)
private theorem q444xRead7Ok : q444xRead7.Valid 9 Sample.v :=
  (Grid.verified6144.1.pullFull 9 0x12573bedcedc6e34186b4)
private def q444xRead8 : Source := ((Grid.page10752.discount.append 512 Grid.page11264.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page13312.discount))
private theorem q444xRead8Ok : q444xRead8.Valid 2048 Sample.v := ((Grid.verified10752.1.append Grid.verified11264.1).append (Grid.verified11776.1.append Grid.verified13312.1))
private def q444xRead9 : Source := (q444xRead8.block 9 0x65703d905d704570319039702d702170157)
private theorem q444xRead9Ok : q444xRead9.Valid 9 Sample.v := (q444xRead8Ok.block (m:=9) (code:=0x65703d905d704570319039702d702170157) (by decide +kernel))
private def q444xRead10 : Source := (q444xRead2.block 9 0x82b0451062b04ab02d1032b026b017e00be)
private theorem q444xRead10Ok : q444xRead10.Valid 9 Sample.v := (q444xRead2Ok.block (m:=9) (code:=0x82b0451062b04ab02d1032b026b017e00be) (by decide +kernel))
private def q444xRead11 : Source := (Grid.aux256.phi.append 256 Grid.aux0.phi)
private theorem q444xRead11Ok : q444xRead11.Valid 512 Sample.phi := (Grid.certified256.phi.append Grid.certified0.phi)
private def q444xRead12 : Source := (q444xRead11.block 9 0x1d4002e01d401d4002e01d401d400010001)
private theorem q444xRead12Ok : q444xRead12.Valid 9 Sample.phi := (q444xRead11Ok.block (m:=9) (code:=0x1d4002e01d401d4002e01d401d400010001) (by decide +kernel))
private def q444xRead13 : Source := (Grid.aux256.dphi.append 256 Grid.aux0.dphi)
private theorem q444xRead13Ok : q444xRead13.Valid 512 Sample.dphi := (Grid.certified256.dphi.append Grid.certified0.dphi)
private def q444xRead14 : Source := (q444xRead13.block 9 0x1d4002e01d401d4002e01d401d400010001)
private theorem q444xRead14Ok : q444xRead14.Valid 9 Sample.dphi := (q444xRead13Ok.block (m:=9) (code:=0x1d4002e01d401d4002e01d401d400010001) (by decide +kernel))
private def q444xRead15 : Source := (q444xRead13.block 9 0x1d5002f01d501d5002f01d501d500020002)
private theorem q444xRead15Ok : q444xRead15.Valid 9 Sample.dphi := (q444xRead13Ok.block (m:=9) (code:=0x1d5002f01d501d5002f01d501d500020002) (by decide +kernel))
private def q444xRead16 : Source := (Grid.aux256.phi.append 256 Grid.aux512.phi)
private theorem q444xRead16Ok : q444xRead16.Valid 512 Sample.phi := (Grid.certified256.phi.append Grid.certified512.phi)
private def q444xRead17 : Source := (q444xRead16.block 9 0xa8012600a800a8012600a800a800a800a8)
private theorem q444xRead17Ok : q444xRead17.Valid 9 Sample.phi := (q444xRead16Ok.block (m:=9) (code:=0xa8012600a800a8012600a800a800a800a8) (by decide +kernel))
private def q444xRead18 : Source := (Grid.aux256.dphi.append 256 Grid.aux512.dphi)
private theorem q444xRead18Ok : q444xRead18.Valid 512 Sample.dphi := (Grid.certified256.dphi.append Grid.certified512.dphi)
private def q444xRead19 : Source := (q444xRead18.block 9 0xa8012600a800a8012600a800a800a800a8)
private theorem q444xRead19Ok : q444xRead19.Valid 9 Sample.dphi := (q444xRead18Ok.block (m:=9) (code:=0xa8012600a800a8012600a800a800a800a8) (by decide +kernel))
private def q444xRead20 : Source := (q444xRead18.block 9 0xa9012700a900a9012700a900a900a900a9)
private theorem q444xRead20Ok : q444xRead20.Valid 9 Sample.dphi := (q444xRead18Ok.block (m:=9) (code:=0xa9012700a900a9012700a900a900a900a9) (by decide +kernel))
private def q444xRead21 : Source := (Grid.aux256.sinc.append 256 Grid.aux0.sinc)
private theorem q444xRead21Ok : q444xRead21.Valid 512 Sample.sinc := (Grid.certified256.sinc.append Grid.certified0.sinc)
private def q444xRead22 : Source := (q444xRead21.block 9 0x1d4002e01d401d4002e01d401d400010001)
private theorem q444xRead22Ok : q444xRead22.Valid 9 Sample.sinc := (q444xRead21Ok.block (m:=9) (code:=0x1d4002e01d401d4002e01d401d400010001) (by decide +kernel))
private def q444xRead23 : Source := (Grid.aux256.sinc.append 256 Grid.aux512.sinc)
private theorem q444xRead23Ok : q444xRead23.Valid 512 Sample.sinc := (Grid.certified256.sinc.append Grid.certified512.sinc)
private def q444xRead24 : Source := (q444xRead23.block 9 0xa9012700a900a9012700a900a900a900a9)
private theorem q444xRead24Ok : q444xRead24.Valid 9 Sample.sinc := (q444xRead23Ok.block (m:=9) (code:=0xa9012700a900a9012700a900a900a900a9) (by decide +kernel))
private def q444xRead25 : Source := (Grid.aux256.th.append 256 Grid.aux0.th)
private theorem q444xRead25Ok : q444xRead25.Valid 512 Sample.th := (Grid.certified256.th.append Grid.certified0.th)
private def q444xRead26 : Source := (q444xRead25.block 9 0x1d4002e01d401d4002e01d401d400010001)
private theorem q444xRead26Ok : q444xRead26.Valid 9 Sample.th := (q444xRead25Ok.block (m:=9) (code:=0x1d4002e01d401d4002e01d401d400010001) (by decide +kernel))
private def q444xRead27 : Source := (Grid.aux256.th.append 256 Grid.aux512.th)
private theorem q444xRead27Ok : q444xRead27.Valid 512 Sample.th := (Grid.certified256.th.append Grid.certified512.th)
private def q444xRead28 : Source := (q444xRead27.block 9 0xa9012700a900a9012700a900a900a900a9)
private theorem q444xRead28Ok : q444xRead28.Valid 9 Sample.th := (q444xRead27Ok.block (m:=9) (code:=0xa9012700a900a9012700a900a900a900a9) (by decide +kernel))
private def q444xRead29 : Source := (((Grid.page11264.discount.append 512 Grid.page11776.discount).append 1024 (Grid.page12288.discount.append 512 Grid.page12800.discount)).append 2048 Grid.page13824.discount)
private theorem q444xRead29Ok : q444xRead29.Valid 2560 Sample.v := (((Grid.verified11264.1.append Grid.verified11776.1).append (Grid.verified12288.1.append Grid.verified12800.1)).append Grid.verified13824.1)
private def q444xRead30 : Source := (q444xRead29.block 9 0x98004c0064004c003a003a002e002200160)
private theorem q444xRead30Ok : q444xRead30.Valid 9 Sample.v := (q444xRead29Ok.block (m:=9) (code:=0x98004c0064004c003a003a002e002200160) (by decide +kernel))
private def q444xRead31 : Source := (Grid.aux256.phi.pull 9 0x35508d46aa11a8d4a050)
private theorem q444xRead31Ok : q444xRead31.Valid 9 Sample.phi :=
  (Grid.certified256.phi.short 9 0x35508d46aa11a8d4a050 (by decide +kernel))
private def q444xRead32 : Source := (Grid.aux256.dphi.pull 9 0x35508d46aa11a8d4a050)
private theorem q444xRead32Ok : q444xRead32.Valid 9 Sample.dphi :=
  (Grid.certified256.dphi.short 9 0x35508d46aa11a8d4a050 (by decide +kernel))
private def q444xRead33 : Source := (Grid.aux256.dphi.pull 9 0x36510d86ca21b0d8a251)
private theorem q444xRead33Ok : q444xRead33.Valid 9 Sample.dphi :=
  (Grid.certified256.dphi.short 9 0x36510d86ca21b0d8a251 (by decide +kernel))
private def q444xRead34 : Source := (((Grid.page11264.price.pull 2 0x38100).append 2 (Grid.page11776.price.pull 3 0x5028080)).append 5 ((Grid.page12288.price.pull 3 0x30000).append 3 (Grid.page13824.price.slice 0 1)))
private theorem q444xRead34Ok : q444xRead34.Valid 9 Sample.U :=
  (((Grid.verified11264.2.pullFull 2 0x38100).append (Grid.verified11776.2.pullFull 3 0x5028080)).append ((Grid.verified12288.2.pullFull 3 0x30000).append (Grid.verified13824.2.slice (i:=0) (m:=1) (by decide +kernel))))
private def q444xRead35 : Source := (((Grid.page11264.price.append 512 Grid.page11776.price).append 1024 (Grid.page12288.price.append 512 Grid.page12800.price)).append 2048 Grid.page14336.price)
private theorem q444xRead35Ok : q444xRead35.Valid 2560 Sample.U := (((Grid.verified11264.2.append Grid.verified11776.2).append (Grid.verified12288.2.append Grid.verified12800.2)).append Grid.verified14336.2)
private def q444xRead36 : Source := (q444xRead35.block 9 0x901058107010581040104010341028101c1)
private theorem q444xRead36Ok : q444xRead36.Valid 9 Sample.U := (q444xRead35Ok.block (m:=9) (code:=0x901058107010581040104010341028101c1) (by decide +kernel))
private def q444xRead37 : Source := (((Grid.page11264.price.append 512 Grid.page11776.price).append 1024 (Grid.page12288.price.append 512 Grid.page12800.price)).append 2048 Grid.page13824.price)
private theorem q444xRead37Ok : q444xRead37.Valid 2560 Sample.U := (((Grid.verified11264.2.append Grid.verified11776.2).append (Grid.verified12288.2.append Grid.verified12800.2)).append Grid.verified13824.2)
private def q444xRead38 : Source := (q444xRead37.block 9 0x98004c0064004c003a003a002e002200160)
private theorem q444xRead38Ok : q444xRead38.Valid 9 Sample.U := (q444xRead37Ok.block (m:=9) (code:=0x98004c0064004c003a003a002e002200160) (by decide +kernel))
private def q444xRead39 : Source := (q444xRead37.block 9 0x98104c1064104c103a103a102e102210161)
private theorem q444xRead39Ok : q444xRead39.Valid 9 Sample.U := (q444xRead37Ok.block (m:=9) (code:=0x98104c1064104c103a103a102e102210161) (by decide +kernel))
private def q444xRead40 : Source := (Grid.page0.discount.pull 9 0x155994e6652a9549e431c)
private theorem q444xRead40Ok : q444xRead40.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x155994e6652a9549e431c)
private def q444xRead41 : Source := (Grid.page0.discount.pull 9 0x77361b4d86c361b0d86c)
private theorem q444xRead41Ok : q444xRead41.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x77361b4d86c361b0d86c)
private def q444xRead42 : Source := (Grid.aux256.psi.pull 9 0x35508d46aa11a8d4a050)
private theorem q444xRead42Ok : q444xRead42.Valid 9 Sample.psi :=
  (Grid.certified256.psi.short 9 0x35508d46aa11a8d4a050 (by decide +kernel))
private def q444xRead43 : Source := (Grid.aux256.psi.pull 9 0x36510d86ca21b0d8a251)
private theorem q444xRead43Ok : q444xRead43.Valid 9 Sample.psi :=
  (Grid.certified256.psi.short 9 0x36510d86ca21b0d8a251 (by decide +kernel))
private def q444xRead44 : Source := (Grid.aux256.psi.append 256 Grid.aux0.psi)
private theorem q444xRead44Ok : q444xRead44.Valid 512 Sample.psi := (Grid.certified256.psi.append Grid.certified0.psi)
private def q444xRead45 : Source := (q444xRead44.block 9 0x1d4002e01d401d4002e01d401d400010001)
private theorem q444xRead45Ok : q444xRead45.Valid 9 Sample.psi := (q444xRead44Ok.block (m:=9) (code:=0x1d4002e01d401d4002e01d401d400010001) (by decide +kernel))
private def q444xRead46 : Source := (Grid.aux256.psi.append 256 Grid.aux512.psi)
private theorem q444xRead46Ok : q444xRead46.Valid 512 Sample.psi := (Grid.certified256.psi.append Grid.certified512.psi)
private def q444xRead47 : Source := (q444xRead46.block 9 0xa9012700a900a9012700a900a900a900a9)
private theorem q444xRead47Ok : q444xRead47.Valid 9 Sample.psi := (q444xRead46Ok.block (m:=9) (code:=0xa9012700a900a9012700a900a900a900a9) (by decide +kernel))
def q444xInput : Cubes := ⟨⟨⟨packedWord(9,40,288233468528164864,0x90000000003000000000480000000030000000002400000000240000000018000000000c000000000000000000),true⟩,⟨packedWord(9,40,288233520067772416,0xb4000000003c0000000054000000003c000000002400000000240000000018000000000c000000000000000000),true⟩⟩,⟨⟨packedWord(9,0,288230409137060577,0x0),true⟩,⟨packedWord(9,0,288230422331200111,0x0),true⟩⟩,⟨⟨packedWord(9,40,288232280902598656,0xbb7c00000000000000000000000000bb7c000000000000000000000000005dbe0000005dbe000000),true⟩,⟨packedWord(9,40,288233086141857792,0xbb7c00000000000000000000000000bb7c0000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(9,37,288231338224386048,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(9,0,288231475663339520,0x0),true⟩⟩⟩
def q444xLeaf : LeafData := ⟨⟨⟨q444xRead1,q444xRead3⟩,⟨⟨packedWord(9,31,288230390647226368,0x5000000060000001000000018000000200000004000000080000000800000000000000),true⟩,⟨q444xRead4,q444xRead5⟩⟩,⟨⟨packedWord(9,35,288232073469100032,0x7100000006600000011c00000019800000028000000050000000070000000078000000000000000),true⟩,⟨q444xRead6,q444xRead7⟩⟩,⟨packedWord(9,0,288256554999991893,0x0),packedWord(9,0,288267026539304589,0x0)⟩,⟨q444xRead9,q444xRead10⟩,⟨⟨q444xRead12,⟨q444xRead14,q444xRead15⟩⟩,⟨q444xRead17,⟨q444xRead19,q444xRead20⟩⟩⟩,⟨q444xRead22,q444xRead24⟩,⟨q444xRead26,q444xRead28⟩,⟨⟨packedWord(9,32,288231476645948790,0x61f14673418b60345b32dcfa82500e547a2b98db8bfceebca46e2478ba6dfa4f),packedWord(9,32,288231477249155918,0x76a99219478cd66769e76c1f8bb0ac177dab48ae9363f63aab436807c580a0eb)⟩,⟨packedWord(9,39,288242728008523014,0x51997e4b15364f8e2fb4b867a69eb900536699d937066ca0c311471a0ce42d57423004443a62010000000000),packedWord(9,39,288247759634750184,0x7d84f92ffa60bc049bcb1824b96449a5b09b41b1d64f558ae443f09e08460353d7c3058b99b3e98000000000)⟩,⟨packedWord(9,37,288230720062643369,0x17caed057c0000000005f2bb415f2f95da0af8000000000be57682be5f2bb415f2f95da0af97caed057c),packedWord(9,38,288230822251422246,0x2be8d7464d0000000002be8d7464dafa35d1934000000000afa35d1936be8d7464d487eca141121fb28504)⟩,⟨packedWord(9,31,288231459825721716,0x74bb623a8ccc2c75a0bea80c4b40c9e7b9f12b321f4276aa1c61d0e11d98a1),true⟩,⟨packedWord(9,38,288231596538647500,0x3cfb2e19dcfb21b94003cfb2e1000f3ecb86773ec86e5000f3ecb84003cfb2e10000000000000000000),true⟩⟩⟩,⟨⟨q444xRead30,(some ⟨⟨q444xRead31,⟨q444xRead32,q444xRead33⟩⟩,⟨q444xRead14,q444xRead20⟩,⟨⟨q444xRead12,⟨q444xRead14,q444xRead15⟩⟩,⟨q444xRead17,⟨q444xRead19,q444xRead20⟩⟩⟩⟩)⟩,⟨⟨q444xRead34,q444xRead36⟩,⟨q444xRead38,q444xRead39⟩,q444xRead40,q444xRead41,⟨packedWord(9,36,288231507764729266,0x4ae87f34e38c0e90664ae87f34e5f069913d5f069913d69e4690777556d0b7b81668f3dc),packedWord(9,35,288231514619569227,0x8afaa216cc57cdc71e2bea885b505b21078a0b6420f16f36230233eea3a7e7493b5712)⟩,⟨packedWord(9,39,288232303606155677,0x4868c1ef74317d4a576a93c029cf90c5f5295da9298d1767e2531a2ecfc31aec13a2431c2f8dd30000000000),packedWord(9,39,288232303606831450,0x4868c58804317d4cadac93c030e144c5f532b6b1298d255cd2531a4ab9a31aec38ab431c2fb2aa8000000000)⟩,⟨packedWord(9,39,288232330321760146,0x58a116116b3d6f56baeeaafc39d89cf5bd5aebb9286461398250c8c27303181c97550319a89a178000000000),packedWord(9,39,288232330322454781,0x58a11a997e3d6f59b06caafc422fd0f5bd66c1b128646f50b250c8dea163181cbcbd8319a8bf528000000000)⟩⟩,⟨⟨packedWord(9,37,288230720062643369,0x17caed057c0000000005f2bb415f2f95da0af8000000000be57682be5f2bb415f2f95da0af97caed057c),packedWord(9,38,288230822251422246,0x2be8d7464d0000000002be8d7464dafa35d1934000000000afa35d1936be8d7464d487eca141121fb28504),packedWord(9,37,288230764547915176,0x1f8f1829810000000007e3c60a607f1e305302000000000fc78c14c0fe3c60a606b8a2d70d15c516b868),packedWord(9,37,288230764547915177,0x1f8f1829810000000007e3c60a607f1e305302000000000fc78c14c0fe3c60a606b8a2d70d15c516b868)⟩,⟨packedWord(9,35,288231345501505693,0x64a7b0608000000001929ec1823253d8304000000000c94f60c11929ec1823253d830464a7b0608),packedWord(9,35,288231399961177908,0x4fa818fb40000000013ea063ed27d40c7da0000000009f5031f693ea063ed13b556642276aacc84),packedWord(9,35,288231373972910920,0x5b1e914d70000000016c7a4535ed8f48a6b800000000b63d229af6c7a4535e1f62eba4c3ec5d749),packedWord(9,35,288231373972910921,0x5b1e914d70000000016c7a4535ed8f48a6b800000000b63d229af6c7a4535e1f62eba4c3ec5d749)⟩,⟨packedWord(9,37,288231184421195372,0x18342d211e476a451da34473b2a651da9147686c65710c53632b88629246e1a7c449f1abcca000000000),packedWord(9,37,288231194345806651,0x1c439a7d8656120b4fababd9b11a558482d3ea69dbb441634edda20b11db26c66448456165c000000000),packedWord(9,37,288231189411372607,0x1a54650e674ee82c572379777a3313ba0b15c86b21732e33590b997192112e4d94491c4204c000000000),packedWord(9,37,288231189411372608,0x1a54650e674ee82c572379777a3313ba0b15c86b21732e33590b997192112e4d94491c4204c000000000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,37,288231318472651690,0x10b001a8e10b9115929ab7b771a8d13c8ba87e0000000003b6d75dd818c778322c9d51f7dd039781732b),packedWord(9,36,288231355487772866,0xffd3a17c024097f14dae5b3d8c99572adf5e0000000007a7677fd16c260f33a1a0ef2e9b07fefbf4d),packedWord(9,37,288231337024174346,0x10919f0eda0f747d10d2be6953d8922468ebd20000000003c59e1f9919e7e36fec6929941f020f25bcf0),packedWord(9,37,288231337024174347,0x10919f0eda0f747d10d2be6953d8922468ebd20000000003c59e1f9919e7e36fec6929941f020f25bcf0)⟩⟩,⟨packedWord(9,39,288232303606155677,0x4868c1ef74317d4a576a93c029cf90c5f5295da9298d1767e2531a2ecfc31aec13a2431c2f8dd30000000000),packedWord(9,39,288232330322454781,0x58a11a997e3d6f59b06caafc422fd0f5bd66c1b128646f50b250c8dea163181cbcbd8319a8bf528000000000),packedWord(9,39,288232316973700907,0x50a7a3f388377eaa44589f73042728ddfaa9116128ff8153f251ff02a7e319968987831afe6ae10000000000),packedWord(9,39,288232316973700908,0x50a7a3f388377eaa44589f73042728ddfaa9116128ff8153f251ff02a7e319968987831afe6ae10000000000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨⟨packedWord(9,0,288256554999991893,0x0),packedWord(9,0,288267026539304589,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q444xRead42,q444xRead43⟩,⟨q444xRead14,q444xRead20⟩,⟨⟨q444xRead12,⟨q444xRead14,q444xRead15⟩⟩,⟨q444xRead17,⟨q444xRead19,q444xRead20⟩⟩⟩,⟨q444xRead45,q444xRead47⟩,⟨packedWord(9,34,288231403495074779,0x3c7fd1f98000000003c7fd1f98f1ff47e6000000000f1ff47e63c7fd1f98f1ff47e63c7fd1f98),packedWord(9,34,288231435514411622,0x2c0d57523000000002c0d57523b0355d48c00000000b0355d48ec0d5752357f084bf15fc212fc)⟩⟩,⟨packedWord(9,39,288232273305431861,0x47e23471082d01cbecec937776641cc4b00385c9091fc2c7d254f0691d631cc79709831e81f3058000000000),packedWord(9,39,288232313881910465,0x5bfe565d7c3d999687c4b101c759fd018543d87920e3d9ec026f61991083546f0514c31b3fd6858000000000),packedWord(9,39,288232293379003567,0x51933f2754351218f2f2a1dadc8d44e2477b77d914c69af36261f214cca3381902b2c31d001c6c0000000000),packedWord(9,39,288232293379003568,0x51933f2754351218f2f2a1dadc8d44e2477b77d914c69af36261f214cca3381902b2c31d001c6c0000000000)⟩⟩)⟩
theorem q444xLeafValid : q444xLeaf.Valid 9 := ⟨⟨⟨q444xRead1Ok,q444xRead3Ok⟩,⟨q444xRead4Ok,q444xRead5Ok⟩,⟨q444xRead6Ok,q444xRead7Ok⟩,⟨q444xRead9Ok,q444xRead10Ok⟩,⟨⟨q444xRead12Ok,⟨q444xRead14Ok,q444xRead15Ok⟩⟩,⟨q444xRead17Ok,⟨q444xRead19Ok,q444xRead20Ok⟩⟩⟩,⟨q444xRead22Ok,q444xRead24Ok⟩,⟨q444xRead26Ok,q444xRead28Ok⟩⟩,⟨⟨q444xRead30Ok,(by intro t ht; cases ht; exact ⟨⟨q444xRead31Ok,⟨q444xRead32Ok,q444xRead33Ok⟩⟩,⟨q444xRead14Ok,q444xRead20Ok⟩,⟨⟨q444xRead12Ok,⟨q444xRead14Ok,q444xRead15Ok⟩⟩,⟨q444xRead17Ok,⟨q444xRead19Ok,q444xRead20Ok⟩⟩⟩⟩)⟩,⟨⟨q444xRead34Ok,q444xRead36Ok⟩,⟨q444xRead38Ok,q444xRead39Ok⟩,q444xRead40Ok,q444xRead41Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q444xRead42Ok,q444xRead43Ok⟩,⟨q444xRead14Ok,q444xRead20Ok⟩,⟨⟨q444xRead12Ok,⟨q444xRead14Ok,q444xRead15Ok⟩⟩,⟨q444xRead17Ok,⟨q444xRead19Ok,q444xRead20Ok⟩⟩⟩,⟨q444xRead45Ok,q444xRead47Ok⟩⟩)⟩
theorem q444xCheck : Mixed.Crossing.direct q444xLeaf 9 pMiddleFour .long q444xInput = true := by decide +kernel
theorem q444xDone  : Solved pMiddleFour .long 1 9 q444xInput := Mixed.Crossing.direct_sound q444xLeafValid q444xCheck
end FreeOrder.FullInfo.Packed.GenFourLong
