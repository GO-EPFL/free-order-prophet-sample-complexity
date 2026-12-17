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
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q96xRead1 : Source := (((Grid.page13824.discount.slice 0 1).append 1 (Grid.page14336.discount.slice 256 1)).append 2 (Grid.page15360.discount.slice 0 1))
private theorem q96xRead1Ok : q96xRead1.Valid 3 Sample.v :=
  (((Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q96xRead2 : Source := ((Grid.page15360.discount.pull 2 0x0).append 2 (Grid.page15872.discount.slice 256 1))
private theorem q96xRead2Ok : q96xRead2.Valid 3 Sample.v :=
  ((Grid.verified15360.1.pullFull 2 0x0).append (Grid.verified15872.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q96xRead3 : Source := (Grid.page0.discount.pull 3 0x2d168b3)
private theorem q96xRead3Ok : q96xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x2d168b3)
private def q96xRead4 : Source := (Grid.page0.discount.pull 3 0x2d56ab4)
private theorem q96xRead4Ok : q96xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x2d56ab4)
private def q96xRead5 : Source := (Grid.page4096.discount.pull 3 0x7a7c9dd)
private theorem q96xRead5Ok : q96xRead5.Valid 3 Sample.v :=
  (Grid.verified4096.1.pullFull 3 0x7a7c9dd)
private def q96xRead6 : Source := (Grid.page4096.discount.pull 3 0x7abcbde)
private theorem q96xRead6Ok : q96xRead6.Valid 3 Sample.v :=
  (Grid.verified4096.1.pullFull 3 0x7abcbde)
private def q96xRead7 : Source := (((Grid.page12288.discount.slice 465 1).append 1 (Grid.page12800.discount.slice 85 1)).append 2 (Grid.page13312.discount.slice 341 1))
private theorem q96xRead7Ok : q96xRead7.Valid 3 Sample.v :=
  (((Grid.verified12288.1.slice (i:=465) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.slice (i:=85) (m:=1) (by decide +kernel))).append (Grid.verified13312.1.slice (i:=341) (m:=1) (by decide +kernel)))
private def q96xRead8 : Source := ((Grid.page14336.discount.pull 2 0x14ba4).append 2 (Grid.page14848.discount.slice 421 1))
private theorem q96xRead8Ok : q96xRead8.Valid 3 Sample.v :=
  ((Grid.verified14336.1.pullFull 2 0x14ba4).append (Grid.verified14848.1.slice (i:=421) (m:=1) (by decide +kernel)))
private def q96xRead9 : Source := ((Grid.aux512.phi.slice 91 1).append 1 (Grid.aux768.phi.pull 2 0xb45a))
private theorem q96xRead9Ok : q96xRead9.Valid 3 Sample.phi :=
  ((Grid.certified512.phi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.short 2 0xb45a (by decide +kernel)))
private def q96xRead10 : Source := ((Grid.aux512.dphi.slice 91 1).append 1 (Grid.aux768.dphi.pull 2 0xb45a))
private theorem q96xRead10Ok : q96xRead10.Valid 3 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.short 2 0xb45a (by decide +kernel)))
private def q96xRead11 : Source := ((Grid.aux512.dphi.slice 92 1).append 1 (Grid.aux768.dphi.pull 2 0xb65b))
private theorem q96xRead11Ok : q96xRead11.Valid 3 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=92) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.short 2 0xb65b (by decide +kernel)))
private def q96xRead12 : Source := ((Grid.aux1024.phi.slice 46 1).append 1 (Grid.aux1536.phi.pull 2 0x154aa))
private theorem q96xRead12Ok : q96xRead12.Valid 3 Sample.phi :=
  ((Grid.certified1024.phi.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.short 2 0x154aa (by decide +kernel)))
private def q96xRead13 : Source := ((Grid.aux1024.dphi.slice 46 1).append 1 (Grid.aux1536.dphi.pull 2 0x154aa))
private theorem q96xRead13Ok : q96xRead13.Valid 3 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.short 2 0x154aa (by decide +kernel)))
private def q96xRead14 : Source := ((Grid.aux1024.dphi.slice 47 1).append 1 (Grid.aux1536.dphi.pull 2 0x156ab))
private theorem q96xRead14Ok : q96xRead14.Valid 3 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.short 2 0x156ab (by decide +kernel)))
private def q96xRead15 : Source := ((Grid.aux512.sinc.slice 91 1).append 1 (Grid.aux768.sinc.pull 2 0xb45a))
private theorem q96xRead15Ok : q96xRead15.Valid 3 Sample.sinc :=
  ((Grid.certified512.sinc.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.short 2 0xb45a (by decide +kernel)))
private def q96xRead16 : Source := ((Grid.aux1024.sinc.slice 47 1).append 1 (Grid.aux1536.sinc.pull 2 0x156ab))
private theorem q96xRead16Ok : q96xRead16.Valid 3 Sample.sinc :=
  ((Grid.certified1024.sinc.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.short 2 0x156ab (by decide +kernel)))
private def q96xRead17 : Source := ((Grid.aux512.th.slice 91 1).append 1 (Grid.aux768.th.pull 2 0xb45a))
private theorem q96xRead17Ok : q96xRead17.Valid 3 Sample.th :=
  ((Grid.certified512.th.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.th.short 2 0xb45a (by decide +kernel)))
private def q96xRead18 : Source := ((Grid.aux1024.th.slice 47 1).append 1 (Grid.aux1536.th.pull 2 0x156ab))
private theorem q96xRead18Ok : q96xRead18.Valid 3 Sample.th :=
  ((Grid.certified1024.th.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.short 2 0x156ab (by decide +kernel)))
private def q96xRead19 : Source := (((Grid.page14336.discount.slice 256 1).append 1 (Grid.page14848.discount.slice 128 1)).append 2 (Grid.page15360.discount.slice 384 1))
private theorem q96xRead19Ok : q96xRead19.Valid 3 Sample.v :=
  (((Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified14848.1.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified15360.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q96xRead20 : Source := ((Grid.aux768.phi.slice 52 1).append 1 (Grid.aux1024.phi.pull 2 0x1c4e2))
private theorem q96xRead20Ok : q96xRead20.Valid 3 Sample.phi :=
  ((Grid.certified768.phi.slice (i:=52) (m:=1) (by decide +kernel)).append (Grid.certified1024.phi.short 2 0x1c4e2 (by decide +kernel)))
private def q96xRead21 : Source := ((Grid.aux768.dphi.slice 52 1).append 1 (Grid.aux1024.dphi.pull 2 0x1c4e2))
private theorem q96xRead21Ok : q96xRead21.Valid 3 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=52) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.short 2 0x1c4e2 (by decide +kernel)))
private def q96xRead22 : Source := ((Grid.aux768.dphi.slice 53 1).append 1 (Grid.aux1024.dphi.pull 2 0x1c6e3))
private theorem q96xRead22Ok : q96xRead22.Valid 3 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=53) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.short 2 0x1c6e3 (by decide +kernel)))
private def q96xRead23 : Source := (((Grid.page13824.price.slice 0 1).append 1 (Grid.page14336.price.slice 256 1)).append 2 (Grid.page15360.price.slice 0 1))
private theorem q96xRead23Ok : q96xRead23.Valid 3 Sample.U :=
  (((Grid.verified13824.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified15360.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q96xRead24 : Source := ((Grid.page15360.price.pull 2 0x201).append 2 (Grid.page15872.price.slice 257 1))
private theorem q96xRead24Ok : q96xRead24.Valid 3 Sample.U :=
  ((Grid.verified15360.2.pullFull 2 0x201).append (Grid.verified15872.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q96xRead25 : Source := (((Grid.page14336.price.slice 256 1).append 1 (Grid.page14848.price.slice 128 1)).append 2 (Grid.page15360.price.slice 384 1))
private theorem q96xRead25Ok : q96xRead25.Valid 3 Sample.U :=
  (((Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified14848.2.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified15360.2.slice (i:=384) (m:=1) (by decide +kernel)))
private def q96xRead26 : Source := (((Grid.page14336.price.slice 257 1).append 1 (Grid.page14848.price.slice 129 1)).append 2 (Grid.page15360.price.slice 385 1))
private theorem q96xRead26Ok : q96xRead26.Valid 3 Sample.U :=
  (((Grid.verified14336.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified14848.2.slice (i:=129) (m:=1) (by decide +kernel))).append (Grid.verified15360.2.slice (i:=385) (m:=1) (by decide +kernel)))
private def q96xRead27 : Source := ((Grid.page512.discount.slice 449 1).append 1 (Grid.page1024.discount.pull 2 0x1fecb))
private theorem q96xRead27Ok : q96xRead27.Valid 3 Sample.v :=
  ((Grid.verified512.1.slice (i:=449) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 2 0x1fecb))
private def q96xRead28 : Source := (Grid.page0.discount.pull 3 0x5c2dd6a)
private theorem q96xRead28Ok : q96xRead28.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x5c2dd6a)
private def q96xRead29 : Source := ((Grid.aux768.psi.slice 52 1).append 1 (Grid.aux1024.psi.pull 2 0x1c4e2))
private theorem q96xRead29Ok : q96xRead29.Valid 3 Sample.psi :=
  ((Grid.certified768.psi.slice (i:=52) (m:=1) (by decide +kernel)).append (Grid.certified1024.psi.short 2 0x1c4e2 (by decide +kernel)))
private def q96xRead30 : Source := ((Grid.aux768.psi.slice 53 1).append 1 (Grid.aux1024.psi.pull 2 0x1c6e3))
private theorem q96xRead30Ok : q96xRead30.Valid 3 Sample.psi :=
  ((Grid.certified768.psi.slice (i:=53) (m:=1) (by decide +kernel)).append (Grid.certified1024.psi.short 2 0x1c6e3 (by decide +kernel)))
private def q96xRead31 : Source := ((Grid.aux512.psi.slice 91 1).append 1 (Grid.aux768.psi.pull 2 0xb45a))
private theorem q96xRead31Ok : q96xRead31.Valid 3 Sample.psi :=
  ((Grid.certified512.psi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified768.psi.short 2 0xb45a (by decide +kernel)))
private def q96xRead32 : Source := ((Grid.aux1024.psi.slice 47 1).append 1 (Grid.aux1536.psi.pull 2 0x156ab))
private theorem q96xRead32Ok : q96xRead32.Valid 3 Sample.psi :=
  ((Grid.certified1024.psi.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified1536.psi.short 2 0x156ab (by decide +kernel)))
private def q96xRead33 : Source := (Grid.page512.discount.pull 3 0x56ab45b)
private theorem q96xRead33Ok : q96xRead33.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x56ab45b)
private def q96xRead34 : Source := ((Grid.page1024.discount.slice 46 1).append 1 (Grid.page1536.discount.pull 2 0x154aa))
private theorem q96xRead34Ok : q96xRead34.Valid 3 Sample.v :=
  ((Grid.verified1024.1.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.pullFull 2 0x154aa))
private def q96xRead35 : Source := ((Grid.page1024.discount.slice 298 1).append 1 (Grid.page1536.discount.pull 2 0xae3a))
private theorem q96xRead35Ok : q96xRead35.Valid 3 Sample.v :=
  ((Grid.verified1024.1.slice (i:=298) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.pullFull 2 0xae3a))
private def q96xRead36 : Source := ((Grid.page2048.discount.slice 62 1).append 1 (Grid.page2560.discount.pull 2 0x3ebc0))
private theorem q96xRead36Ok : q96xRead36.Valid 3 Sample.v :=
  ((Grid.verified2048.1.slice (i:=62) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.pullFull 2 0x3ebc0))
def q96xInput : Cubes := ⟨⟨⟨packedWord(3,39,288234087003455488,0x180000000018000000000000000000),true⟩,⟨packedWord(3,38,288234499320315904,0x30000000000000000000000000000),true⟩⟩,⟨⟨packedWord(3,0,288230469610200104,0x0),true⟩,⟨packedWord(3,0,288230492699944289,0x0),true⟩⟩,⟨⟨packedWord(3,40,288232280902598656,0xbb7c000000bb7c0000000000000000),true⟩,⟨packedWord(3,41,288233086141857792,0x5dbe0000002edf00000000000000000),true⟩⟩,⟨⟨packedWord(3,0,288231475663339520,0x0),true⟩,⟨packedWord(3,0,288256764430778368,0x0),true⟩⟩⟩
def q96xLeaf : LeafData := ⟨⟨⟨q96xRead1,q96xRead2⟩,⟨⟨packedWord(3,29,288230424201658368,0x4000000200000000000000),true⟩,⟨q96xRead3,q96xRead4⟩⟩,⟨⟨packedWord(3,32,288231603707052032,0xc00000007000000000000000),true⟩,⟨q96xRead5,q96xRead6⟩⟩,⟨packedWord(3,0,288240748902917111,0x0),packedWord(3,0,288243311582626889,0x0)⟩,⟨q96xRead7,q96xRead8⟩,⟨⟨q96xRead9,⟨q96xRead10,q96xRead11⟩⟩,⟨q96xRead12,⟨q96xRead13,q96xRead14⟩⟩⟩,⟨q96xRead15,q96xRead16⟩,⟨q96xRead17,q96xRead18⟩,⟨⟨packedWord(3,29,288231476299186155,0x22844fbaacbf398),packedWord(3,30,288231477063989704,0x9838da4ae2aa230)⟩,⟨packedWord(3,36,288235449685231895,0xa33f5866f1a1dd85fe000000000),packedWord(3,35,288236798249318012,0x1dcf4e3c0c000000002809553fb)⟩,⟨packedWord(3,38,288230655965295302,0x26b76cef5f),packedWord(3,38,288230822251422246,0x2be8d7464d)⟩,⟨packedWord(3,29,288231428566199226,0x245fb21f6100111),true⟩,⟨packedWord(3,39,288231595638460944,0x128f9a0f6e251f341edc0000000000),true⟩⟩⟩,⟨⟨q96xRead19,(some ⟨⟨q96xRead20,⟨q96xRead21,q96xRead22⟩⟩,⟨q96xRead10,q96xRead14⟩,⟨⟨q96xRead9,⟨q96xRead10,q96xRead11⟩⟩,⟨q96xRead12,⟨q96xRead13,q96xRead14⟩⟩⟩⟩)⟩,⟨⟨q96xRead23,q96xRead24⟩,⟨q96xRead25,q96xRead26⟩,q96xRead27,q96xRead28,⟨packedWord(3,33,288231497526670114,0x22672156d13390ab6),packedWord(3,34,288231502144144801,0x53c0d646ae797deaa)⟩,⟨packedWord(3,38,288232614601341201,0x2bb1c0db2059c2cce1dc000000000),packedWord(3,38,288232614602252638,0x2bb1c3491f59c2d1c6a0000000000)⟩,⟨packedWord(3,37,288232802267185115,0x4fb636e9ac000000000000000000),packedWord(3,37,288232802268255783,0x4fb63b9adc000000000000000000)⟩⟩,⟨⟨packedWord(3,38,288230655965295302,0x26b76cef5f),packedWord(3,38,288230822251422246,0x2be8d7464d),packedWord(3,38,288230720062643369,0x29ea9f8a80),packedWord(3,38,288230720062643370,0x29ea9f8a80)⟩,⟨packedWord(3,37,288231152357380989,0x163f410417),packedWord(3,36,288231285213644042,0xb7c14bc32),packedWord(3,37,288231218481918010,0x1123db24a2),packedWord(3,37,288231218481918011,0x1123db24a2)⟩,⟨packedWord(3,36,288231288375783306,0xbf32f248565efac3da000000000),packedWord(3,35,288231339700385347,0x1361c5f14000000000000000000),packedWord(3,36,288231315739084308,0x816dcdb3e2e2932dbe000000000),packedWord(3,36,288231315739084309,0x816dcdb3e2e2932dbe000000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,35,288231365392889028,0x1012aba768000000005c357a7c7),packedWord(3,35,288231415422332981,0x926fdb7180000000040126068c),packedWord(3,35,288231391793606528,0xc7fb373bc00000000524ce5e02),packedWord(3,35,288231391793606529,0xc7fb373bc00000000524ce5e02)⟩⟩,⟨packedWord(3,38,288232614601341201,0x2bb1c0db2059c2cce1dc000000000),packedWord(3,37,288232802268255783,0x4fb63b9adc000000000000000000),packedWord(3,37,288232710981933569,0x7d904170b1591fc3c7c000000000),packedWord(3,37,288232710981933570,0x7d904170b1591fc3c7c000000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨⟨packedWord(3,0,288240748902917111,0x0),packedWord(3,0,288243311582626889,0x0),packedWord(3,0,288241889362473863,0x0),packedWord(3,0,288241889362473864,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q96xRead29,q96xRead30⟩,⟨q96xRead10,q96xRead14⟩,⟨⟨q96xRead9,⟨q96xRead10,q96xRead11⟩⟩,⟨q96xRead12,⟨q96xRead13,q96xRead14⟩⟩⟩,⟨q96xRead31,q96xRead32⟩,⟨packedWord(3,37,288231262528884079,0x11a32b9067),packedWord(3,35,288231364507374541,0x77ead43de)⟩⟩,⟨packedWord(3,38,288232522767714049,0x26fe1e77ad41050d88cc000000000),packedWord(3,37,288232772943529917,0x5174902da4000000000998188075),packedWord(3,37,288232659199220446,0x69569ba028954b28d16000000000),packedWord(3,37,288232659199220447,0x69569ba028954b28d16000000000)⟩⟩)⟩
theorem q96xLeafValid : q96xLeaf.Valid 3 := ⟨⟨⟨q96xRead1Ok,q96xRead2Ok⟩,⟨q96xRead3Ok,q96xRead4Ok⟩,⟨q96xRead5Ok,q96xRead6Ok⟩,⟨q96xRead7Ok,q96xRead8Ok⟩,⟨⟨q96xRead9Ok,⟨q96xRead10Ok,q96xRead11Ok⟩⟩,⟨q96xRead12Ok,⟨q96xRead13Ok,q96xRead14Ok⟩⟩⟩,⟨q96xRead15Ok,q96xRead16Ok⟩,⟨q96xRead17Ok,q96xRead18Ok⟩⟩,⟨⟨q96xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q96xRead20Ok,⟨q96xRead21Ok,q96xRead22Ok⟩⟩,⟨q96xRead10Ok,q96xRead14Ok⟩,⟨⟨q96xRead9Ok,⟨q96xRead10Ok,q96xRead11Ok⟩⟩,⟨q96xRead12Ok,⟨q96xRead13Ok,q96xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q96xRead23Ok,q96xRead24Ok⟩,⟨q96xRead25Ok,q96xRead26Ok⟩,q96xRead27Ok,q96xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q96xRead29Ok,q96xRead30Ok⟩,⟨q96xRead10Ok,q96xRead14Ok⟩,⟨⟨q96xRead9Ok,⟨q96xRead10Ok,q96xRead11Ok⟩⟩,⟨q96xRead12Ok,⟨q96xRead13Ok,q96xRead14Ok⟩⟩⟩,⟨q96xRead31Ok,q96xRead32Ok⟩⟩)⟩
def q96xPay : BasicRead := ⟨⟨q96xRead33,q96xRead34⟩,⟨q96xRead35,q96xRead36⟩,(.right ⟨packedWord(3,42,288237140875562699,0x2759a2c69b05134788c8c00000000000),packedWord(3,41,288240623258570042,0x5e9ba9b25bc00000000006640141650)⟩ ⟨⟨packedWord(3,38,288232614601341201,0x2bb1c0db2059c2cce1dc000000000),packedWord(3,37,288232802268255783,0x4fb63b9adc000000000000000000)⟩,⟨packedWord(3,35,288230455321272712,0x4cfbe03a5387fdd6f),packedWord(3,37,288230560657297352,0x33db92221dc5fa5cc9)⟩⟩),⟨packedWord(3,41,288233603712538453,0x169f5038ff6),packedWord(3,41,288233603712538454,0x169f5038ff6)⟩,⟨packedWord(3,44,288262508590003872,0xd4bfae97997606e4f26ed000000000000),packedWord(3,44,288262508590003873,0xd4bfae97997606e4f26ed000000000000)⟩⟩
theorem q96xPayValid : q96xPay.Valid 3 := ⟨⟨q96xRead33Ok,q96xRead34Ok⟩,⟨q96xRead35Ok,q96xRead36Ok⟩⟩
theorem q96xCheck : Mixed.LeafData.basic q96xLeaf 3 pMidEight .post q96xInput q96xPay = true := by decide +kernel
theorem q96xDone  : Solved pMidEight .post 1 3 q96xInput := Mixed.basic q96xLeafValid q96xPayValid q96xCheck
end FreeOrder.FullInfo.Packed.GenEightPost
