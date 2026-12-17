import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q28xRead1 : Source := (((Grid.page10752.discount.append 512 Grid.page12288.discount).append 1024 (Grid.page13824.discount.append 512 Grid.page15360.discount)).append 2048 Grid.page3072.discount)
private theorem q28xRead1Ok : q28xRead1.Valid 2560 Sample.v := (((Grid.verified10752.1.append Grid.verified12288.1).append (Grid.verified13824.1.append Grid.verified15360.1)).append Grid.verified3072.1)
private def q28xRead2 : Source := (q28xRead1.block 5 0x8000600040002000000)
private theorem q28xRead2Ok : q28xRead2.Valid 5 Sample.v := (q28xRead1Ok.block (m:=5) (code:=0x8000600040002000000) (by decide +kernel))
private def q28xRead3 : Source := (((Grid.page12288.discount.append 512 Grid.page13824.discount).append 1024 (Grid.page15360.discount.append 512 Grid.page16896.discount)).append 2048 Grid.page6144.discount)
private theorem q28xRead3Ok : q28xRead3.Valid 2560 Sample.v := (((Grid.verified12288.1.append Grid.verified13824.1).append (Grid.verified15360.1.append Grid.verified16896.1)).append Grid.verified6144.1)
private def q28xRead4 : Source := (q28xRead3.block 5 0x8000600040002000000)
private theorem q28xRead4Ok : q28xRead4.Valid 5 Sample.v := (q28xRead3Ok.block (m:=5) (code:=0x8000600040002000000) (by decide +kernel))
private def q28xRead5 : Source := (Grid.page0.discount.pull 5 0x99cca5d28)
private theorem q28xRead5Ok : q28xRead5.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x99cca5d28)
private def q28xRead6 : Source := (Grid.page0.discount.pull 5 0x19a4ce5f29)
private theorem q28xRead6Ok : q28xRead6.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x19a4ce5f29)
private def q28xRead7 : Source := ((Grid.page3072.discount.pull 4 0x6d3518cab).append 4 (Grid.page1536.discount.slice 225 1))
private theorem q28xRead7Ok : q28xRead7.Valid 5 Sample.v :=
  ((Grid.verified3072.1.pullFull 4 0x6d3518cab).append (Grid.verified1536.1.slice (i:=225) (m:=1) (by decide +kernel)))
private def q28xRead8 : Source := ((Grid.page3072.discount.pull 4 0x6db558eac).append 4 (Grid.page1536.discount.slice 226 1))
private theorem q28xRead8Ok : q28xRead8.Valid 5 Sample.v :=
  ((Grid.verified3072.1.pullFull 4 0x6db558eac).append (Grid.verified1536.1.slice (i:=226) (m:=1) (by decide +kernel)))
private def q28xRead9 : Source := (((Grid.page9728.discount.append 512 Grid.page11264.discount).append 1024 (Grid.page12800.discount.append 512 Grid.page14336.discount)).append 2048 Grid.page2560.discount)
private theorem q28xRead9Ok : q28xRead9.Valid 2560 Sample.v := (((Grid.verified9728.1.append Grid.verified11264.1).append (Grid.verified12800.1.append Grid.verified14336.1)).append Grid.verified2560.1)
private def q28xRead10 : Source := (q28xRead9.block 5 0x86606cc04cc02cc00cc)
private theorem q28xRead10Ok : q28xRead10.Valid 5 Sample.v := (q28xRead9Ok.block (m:=5) (code:=0x86606cc04cc02cc00cc) (by decide +kernel))
private def q28xRead11 : Source := (((Grid.page11776.discount.append 512 Grid.page13312.discount).append 1024 (Grid.page14848.discount.append 512 Grid.page16384.discount)).append 2048 Grid.page6144.discount)
private theorem q28xRead11Ok : q28xRead11.Valid 2560 Sample.v := (((Grid.verified11776.1.append Grid.verified13312.1).append (Grid.verified14848.1.append Grid.verified16384.1)).append Grid.verified6144.1)
private def q28xRead12 : Source := (q28xRead11.block 5 0x8000675047602770079)
private theorem q28xRead12Ok : q28xRead12.Valid 5 Sample.v := (q28xRead11Ok.block (m:=5) (code:=0x8000675047602770079) (by decide +kernel))
private def q28xRead13 : Source := ((Grid.aux256.phi.pull 4 0x452251086).append 4 (Grid.aux0.phi.slice 0 1))
private theorem q28xRead13Ok : q28xRead13.Valid 5 Sample.phi :=
  ((Grid.certified256.phi.short 4 0x452251086 (by decide +kernel)).append (Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)))
private def q28xRead14 : Source := ((Grid.aux256.dphi.pull 4 0x452251086).append 4 (Grid.aux0.dphi.slice 0 1))
private theorem q28xRead14Ok : q28xRead14.Valid 5 Sample.dphi :=
  ((Grid.certified256.dphi.short 4 0x452251086 (by decide +kernel)).append (Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)))
private def q28xRead15 : Source := ((Grid.aux256.dphi.pull 4 0x45a291287).append 4 (Grid.aux0.dphi.slice 1 1))
private theorem q28xRead15Ok : q28xRead15.Valid 5 Sample.dphi :=
  ((Grid.certified256.dphi.short 4 0x45a291287 (by decide +kernel)).append (Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)))
private def q28xRead16 : Source := ((Grid.aux768.phi.pull 4 0x198cc6633).append 4 (Grid.aux256.phi.slice 153 1))
private theorem q28xRead16Ok : q28xRead16.Valid 5 Sample.phi :=
  ((Grid.certified768.phi.short 4 0x198cc6633 (by decide +kernel)).append (Grid.certified256.phi.slice (i:=153) (m:=1) (by decide +kernel)))
private def q28xRead17 : Source := ((Grid.aux768.dphi.pull 4 0x198cc6633).append 4 (Grid.aux256.dphi.slice 153 1))
private theorem q28xRead17Ok : q28xRead17.Valid 5 Sample.dphi :=
  ((Grid.certified768.dphi.short 4 0x198cc6633 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=153) (m:=1) (by decide +kernel)))
private def q28xRead18 : Source := ((Grid.aux768.dphi.pull 4 0x1a0d06834).append 4 (Grid.aux256.dphi.slice 154 1))
private theorem q28xRead18Ok : q28xRead18.Valid 5 Sample.dphi :=
  ((Grid.certified768.dphi.short 4 0x1a0d06834 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=154) (m:=1) (by decide +kernel)))
private def q28xRead19 : Source := ((Grid.aux256.sinc.pull 4 0x452251086).append 4 (Grid.aux0.sinc.slice 0 1))
private theorem q28xRead19Ok : q28xRead19.Valid 5 Sample.sinc :=
  ((Grid.certified256.sinc.short 4 0x452251086 (by decide +kernel)).append (Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)))
private def q28xRead20 : Source := ((Grid.aux768.sinc.pull 4 0x1a0d06834).append 4 (Grid.aux256.sinc.slice 154 1))
private theorem q28xRead20Ok : q28xRead20.Valid 5 Sample.sinc :=
  ((Grid.certified768.sinc.short 4 0x1a0d06834 (by decide +kernel)).append (Grid.certified256.sinc.slice (i:=154) (m:=1) (by decide +kernel)))
private def q28xRead21 : Source := ((Grid.aux256.th.pull 4 0x452251086).append 4 (Grid.aux0.th.slice 0 1))
private theorem q28xRead21Ok : q28xRead21.Valid 5 Sample.th :=
  ((Grid.certified256.th.short 4 0x452251086 (by decide +kernel)).append (Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)))
private def q28xRead22 : Source := ((Grid.aux768.th.pull 4 0x1a0d06834).append 4 (Grid.aux256.th.slice 154 1))
private theorem q28xRead22Ok : q28xRead22.Valid 5 Sample.th :=
  ((Grid.certified768.th.short 4 0x1a0d06834 (by decide +kernel)).append (Grid.certified256.th.slice (i:=154) (m:=1) (by decide +kernel)))
def q28xInput : Cubes := ⟨⟨⟨packedWord(5,42,288231200785432576,0xc0000000002a00000000090000000001e000000000),true⟩,⟨packedWord(5,42,288232025419153408,0xa80000000024000000000780000000018000000000),true⟩⟩,⟨⟨packedWord(5,0,288230530083339632,0x0),true⟩,⟨packedWord(5,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(5,40,288230376151711744,0xaff7ffffffafcfffffffaf2fffffffae3fffffff),true⟩,⟨packedWord(5,40,288230925907525632,0x8000000000800000000080000000008000000000),true⟩⟩,⟨⟨packedWord(5,39,288230376151711744,0xb3c78ed2fb60bac5b0beab060455b50a9258d23),true⟩,⟨packedWord(5,38,288231230329136113,0xae7ffae07e9c5a380cd9c9b5b18623583d3216),true⟩⟩⟩
def q28xContract : ContractData := ⟨⟨q28xRead2,q28xRead4⟩,⟨⟨packedWord(5,37,288230376151711744,0x9980000004c800000025c0000001280000000),true⟩,⟨q28xRead5,q28xRead6⟩⟩,⟨⟨packedWord(5,39,288230848866549760,0xbf200000017cc0000002f280000005ca0000000),true⟩,⟨q28xRead7,q28xRead8⟩⟩,⟨packedWord(5,0,288235873709850604,0x0),packedWord(5,0,288238229806195891,0x0)⟩,⟨q28xRead10,q28xRead12⟩,⟨⟨q28xRead13,⟨q28xRead14,q28xRead15⟩⟩,⟨q28xRead16,⟨q28xRead17,q28xRead18⟩⟩⟩,⟨q28xRead19,q28xRead20⟩,⟨q28xRead21,q28xRead22⟩,⟨⟨packedWord(5,36,288231476011672602,0xd550ac28f0000000000173312530484f935f0b0623ab6),packedWord(5,39,288231476571301233,0x5fb1aaef64000000000000f239c1ec05e8fdde381cef845df)⟩,⟨packedWord(5,40,288232991712937065,0xe7fd9707dd24771c93c61c39fc332f10826041bb0000000000),packedWord(5,42,288234232097453303,0x255360430aa088bf602b381aa0b3957b03edb65627c0000000000)⟩,⟨packedWord(5,0,288231475663339520,0x0),packedWord(5,39,288231475663339520,0xe8dc0a007bd30b0300dfb0b995823f81a71dc04)⟩,⟨packedWord(5,40,288230376151711744,0xed80acc0f0ed9cbc50b6edd844ca16ee56e11225),true⟩,⟨packedWord(5,38,288230925907525632,0xd3cc639fd74f3300f3bd3cd1c9de34f3752ae3),true⟩⟩⟩
theorem q28xContractValid : q28xContract.Valid 5 := ⟨⟨q28xRead2Ok,q28xRead4Ok⟩,⟨q28xRead5Ok,q28xRead6Ok⟩,⟨q28xRead7Ok,q28xRead8Ok⟩,⟨q28xRead10Ok,q28xRead12Ok⟩,⟨⟨q28xRead13Ok,⟨q28xRead14Ok,q28xRead15Ok⟩⟩,⟨q28xRead16Ok,⟨q28xRead17Ok,q28xRead18Ok⟩⟩⟩,⟨q28xRead19Ok,q28xRead20Ok⟩,⟨q28xRead21Ok,q28xRead22Ok⟩⟩
def q28xLeft : Cubes := ⟨⟨⟨packedWord(5,42,288231200785432576,0xc0000000002a00000000090000000001e000000000),true⟩,⟨packedWord(5,42,288232025419153408,0xa80000000024000000000780000000018000000000),true⟩⟩,⟨⟨packedWord(5,0,288230530083339632,0x0),true⟩,⟨packedWord(5,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(5,40,288230376151711744,0xaff7ffffffafcfffffffaf2fffffffae3fffffff),true⟩,⟨packedWord(5,40,288230925907525632,0x8000000000800000000080000000008000000000),true⟩⟩,⟨⟨packedWord(5,39,288230376151711744,0xb3f16b78df6134cb6292ac6b6fb3250eac37f8d),true⟩,⟨packedWord(5,39,288230803240423928,0x8307288794ff025e709de82ea6842b8bdd7fb18),true⟩⟩⟩
def q28xRight : Cubes := ⟨⟨⟨packedWord(5,42,288231200785432576,0xc0000000002a00000000090000000001e000000000),true⟩,⟨packedWord(5,42,288232025419153408,0xa80000000024000000000780000000018000000000),true⟩⟩,⟨⟨packedWord(5,0,288230530083339632,0x0),true⟩,⟨packedWord(5,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(5,40,288230376151711744,0xaff7ffffffafcfffffffaf2fffffffae3fffffff),true⟩,⟨packedWord(5,40,288230925907525632,0x8000000000800000000080000000008000000000),true⟩⟩,⟨⟨packedWord(5,39,288230803240423928,0x8307288794ff025e709de82ea6842b8bdd7fb18),true⟩,⟨packedWord(5,38,288231230329136113,0xa439cb2c92733fc5fa991f8eeaa9a090ec76a3),true⟩⟩⟩
theorem q28xCheck : Quick.ContractData.branchTo q28xContract 5 .small q28xInput .b ⟨packedWord(5,39,288230719883313153,0x4ff7ffffff000000000000a000000006400000001b8000000),true⟩ ⟨packedWord(5,36,288230437410216721,0xaf8af8afaaf8af8afaaf8af8afaaf8af8afa),true⟩ q28xLeft q28xRight = true := by decide +kernel
theorem q28xDone : Links .small 5 q28xInput q28xLeft q28xRight := Links.quick q28xContractValid q28xCheck
end FreeOrder.FullInfo.Packed.GenMidTenSmall
