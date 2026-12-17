import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page30
import FreeOrder.FullInfo.AuxGrid.Page37
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile61440
import FreeOrder.FullInfo.HighGrid.Tile66048
import FreeOrder.FullInfo.HighGrid.Tile72192
import FreeOrder.FullInfo.HighGrid.Tile76800
import FreeOrder.FullInfo.HighGrid.Tile78336
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile90624
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page32
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page34
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page40
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page43
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreeLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q229xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q229xRead1Ok : q229xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q229xRead2 : Source := (q229xRead1.block 14 0x2000800060004000800080006000600040004000200020000000000)
private theorem q229xRead2Ok : q229xRead2.Valid 14 Sample.v := (q229xRead1Ok.block (m:=14) (code:=0x2000800060004000800080006000600040004000200020000000000) (by decide +kernel))
private def q229xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q229xRead3Ok : q229xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q229xRead4 : Source := (q229xRead3.block 14 0x2000800060004000800080006000600040004000200020000000000)
private theorem q229xRead4Ok : q229xRead4.Valid 14 Sample.v := (q229xRead3Ok.block (m:=14) (code:=0x2000800060004000800080006000600040004000200020000000000) (by decide +kernel))
private def q229xRead5 : Source := (Grid.page0.discount.pull 14 0x5229148a46629198a46629198a46629)
private theorem q229xRead5Ok : q229xRead5.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x5229148a46629198a46629198a46629)
private def q229xRead6 : Source := (Grid.page0.discount.pull 14 0x542a150a8682a1a0a8682a1a0a8682a)
private theorem q229xRead6Ok : q229xRead6.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x542a150a8682a1a0a8682a1a0a8682a)
private def q229xRead7 : Source := (Grid.page7168.discount.pull 14 0x1a0d068341b8206e081b8206e081b82)
private theorem q229xRead7Ok : q229xRead7.Valid 14 Sample.v :=
  (Grid.verified7168.1.pullFull 14 0x1a0d068341b8206e081b8206e081b82)
private def q229xRead8 : Source := (Grid.page7168.discount.pull 14 0x1c0e070381d830760c1d830760c1d83)
private theorem q229xRead8Ok : q229xRead8.Valid 14 Sample.v :=
  (Grid.verified7168.1.pullFull 14 0x1c0e070381d830760c1d830760c1d83)
private def q229xRead9 : Source := ((Grid.page1024.discount.append 512 Grid.page2560.discount).append 1024 (Grid.page8704.discount.append 512 Grid.page14848.discount))
private theorem q229xRead9Ok : q229xRead9.Valid 2048 Sample.v := ((Grid.verified1024.1.append Grid.verified2560.1).append (Grid.verified8704.1.append Grid.verified14848.1))
private def q229xRead10 : Source := (q229xRead9.block 14 0xd000d000d000d000d07a0000d05a0000d03a0000d0182000d0182)
private theorem q229xRead10Ok : q229xRead10.Valid 14 Sample.v := (q229xRead9Ok.block (m:=14) (code:=0xd000d000d000d000d07a0000d05a0000d03a0000d0182000d0182) (by decide +kernel))
private def q229xRead11 : Source := ((((Grid.page42496.discount.append 512 Grid.page34816.discount).append 1024 (Grid.page48640.discount.append 512 Grid.page40960.discount)).append 2048 ((Grid.page54784.discount.append 512 Grid.page47104.discount).append 1024 (Grid.page60928.discount.append 512 Grid.page53248.discount))).append 4096 (((Grid.page67072.discount.append 512 Grid.page59392.discount).append 1024 (Grid.page24064.discount.append 512 Grid.page30208.discount)).append 2048 (Grid.page36352.discount.append 512 Grid.page17920.discount)))
private theorem q229xRead11Ok : q229xRead11.Valid 7168 Sample.v := ((((Grid.verified42496.1.append Grid.verified34816.1).append (Grid.verified48640.1.append Grid.verified40960.1)).append ((Grid.verified54784.1.append Grid.verified47104.1).append (Grid.verified60928.1.append Grid.verified53248.1))).append (((Grid.verified67072.1.append Grid.verified59392.1).append (Grid.verified24064.1.append Grid.verified30208.1)).append (Grid.verified36352.1.append Grid.verified17920.1)))
private def q229xRead12 : Source := (q229xRead11.block 14 0x1bb319b317b315b3139c11b00f9c0db00b9c09b0079c05b0039c01b0)
private theorem q229xRead12Ok : q229xRead12.Valid 14 Sample.v := (q229xRead11Ok.block (m:=14) (code:=0x1bb319b317b315b3139c11b00f9c0db00b9c09b0079c05b0039c01b0) (by decide +kernel))
private def q229xRead13 : Source := ((Grid.aux30720.phi.append 256 Grid.aux38400.phi).append 512 Grid.aux61440.phi)
private theorem q229xRead13Ok : q229xRead13.Valid 768 Sample.phi := ((Grid.certified30720.phi.append Grid.certified38400.phi).append Grid.certified61440.phi)
private def q229xRead14 : Source := (q229xRead13.block 14 0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f)
private theorem q229xRead14Ok : q229xRead14.Valid 14 Sample.phi := (q229xRead13Ok.block (m:=14) (code:=0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f) (by decide +kernel))
private def q229xRead15 : Source := ((Grid.aux30720.dphi.append 256 Grid.aux38400.dphi).append 512 Grid.aux61440.dphi)
private theorem q229xRead15Ok : q229xRead15.Valid 768 Sample.dphi := ((Grid.certified30720.dphi.append Grid.certified38400.dphi).append Grid.certified61440.dphi)
private def q229xRead16 : Source := (q229xRead15.block 14 0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f)
private theorem q229xRead16Ok : q229xRead16.Valid 14 Sample.dphi := (q229xRead15Ok.block (m:=14) (code:=0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f) (by decide +kernel))
private def q229xRead17 : Source := (q229xRead15.block 14 0x24d024d024d024d0164005001640050016400500164005001640050)
private theorem q229xRead17Ok : q229xRead17.Valid 14 Sample.dphi := (q229xRead15Ok.block (m:=14) (code:=0x24d024d024d024d0164005001640050016400500164005001640050) (by decide +kernel))
private def q229xRead18 : Source := (((Grid.aux66048.phi.append 256 Grid.aux66304.phi).append 512 (Grid.aux72192.phi.append 256 Grid.aux72448.phi)).append 1024 ((Grid.aux76800.phi.append 256 Grid.aux78592.phi).append 512 (Grid.aux84736.phi.append 256 Grid.aux90880.phi)))
private theorem q229xRead18Ok : q229xRead18.Valid 2048 Sample.phi := (((Grid.certified66048.phi.append Grid.certified66304.phi).append (Grid.certified72192.phi.append Grid.certified72448.phi)).append ((Grid.certified76800.phi.append Grid.certified78592.phi).append (Grid.certified84736.phi.append Grid.certified90880.phi)))
private def q229xRead19 : Source := (q229xRead18.block 14 0x3f307f306f305f307f3045f06f3045f05f3045f03f3027e01f3007e)
private theorem q229xRead19Ok : q229xRead19.Valid 14 Sample.phi := (q229xRead18Ok.block (m:=14) (code:=0x3f307f306f305f307f3045f06f3045f05f3045f03f3027e01f3007e) (by decide +kernel))
private def q229xRead20 : Source := (((Grid.aux66048.dphi.append 256 Grid.aux66304.dphi).append 512 (Grid.aux72192.dphi.append 256 Grid.aux72448.dphi)).append 1024 ((Grid.aux76800.dphi.append 256 Grid.aux78592.dphi).append 512 (Grid.aux84736.dphi.append 256 Grid.aux90880.dphi)))
private theorem q229xRead20Ok : q229xRead20.Valid 2048 Sample.dphi := (((Grid.certified66048.dphi.append Grid.certified66304.dphi).append (Grid.certified72192.dphi.append Grid.certified72448.dphi)).append ((Grid.certified76800.dphi.append Grid.certified78592.dphi).append (Grid.certified84736.dphi.append Grid.certified90880.dphi)))
private def q229xRead21 : Source := (q229xRead20.block 14 0x3f307f306f305f307f3045f06f3045f05f3045f03f3027e01f3007e)
private theorem q229xRead21Ok : q229xRead21.Valid 14 Sample.dphi := (q229xRead20Ok.block (m:=14) (code:=0x3f307f306f305f307f3045f06f3045f05f3045f03f3027e01f3007e) (by decide +kernel))
private def q229xRead22 : Source := (q229xRead20.block 14 0x3f407f406f405f407f4046006f4046005f4046003f4027f01f4007f)
private theorem q229xRead22Ok : q229xRead22.Valid 14 Sample.dphi := (q229xRead20Ok.block (m:=14) (code:=0x3f407f406f405f407f4046006f4046005f4046003f4027f01f4007f) (by decide +kernel))
private def q229xRead23 : Source := ((Grid.aux30720.sinc.append 256 Grid.aux38400.sinc).append 512 Grid.aux61440.sinc)
private theorem q229xRead23Ok : q229xRead23.Valid 768 Sample.sinc := ((Grid.certified30720.sinc.append Grid.certified38400.sinc).append Grid.certified61440.sinc)
private def q229xRead24 : Source := (q229xRead23.block 14 0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f)
private theorem q229xRead24Ok : q229xRead24.Valid 14 Sample.sinc := (q229xRead23Ok.block (m:=14) (code:=0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f) (by decide +kernel))
private def q229xRead25 : Source := (((Grid.aux66048.sinc.append 256 Grid.aux66304.sinc).append 512 (Grid.aux72192.sinc.append 256 Grid.aux72448.sinc)).append 1024 ((Grid.aux76800.sinc.append 256 Grid.aux78592.sinc).append 512 (Grid.aux84736.sinc.append 256 Grid.aux90880.sinc)))
private theorem q229xRead25Ok : q229xRead25.Valid 2048 Sample.sinc := (((Grid.certified66048.sinc.append Grid.certified66304.sinc).append (Grid.certified72192.sinc.append Grid.certified72448.sinc)).append ((Grid.certified76800.sinc.append Grid.certified78592.sinc).append (Grid.certified84736.sinc.append Grid.certified90880.sinc)))
private def q229xRead26 : Source := (q229xRead25.block 14 0x3f407f406f405f407f4046006f4046005f4046003f4027f01f4007f)
private theorem q229xRead26Ok : q229xRead26.Valid 14 Sample.sinc := (q229xRead25Ok.block (m:=14) (code:=0x3f407f406f405f407f4046006f4046005f4046003f4027f01f4007f) (by decide +kernel))
private def q229xRead27 : Source := ((Grid.aux30720.th.append 256 Grid.aux38400.th).append 512 Grid.aux61440.th)
private theorem q229xRead27Ok : q229xRead27.Valid 768 Sample.th := ((Grid.certified30720.th.append Grid.certified38400.th).append Grid.certified61440.th)
private def q229xRead28 : Source := (q229xRead27.block 14 0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f)
private theorem q229xRead28Ok : q229xRead28.Valid 14 Sample.th := (q229xRead27Ok.block (m:=14) (code:=0x24c024c024c024c0163004f0163004f0163004f0163004f0163004f) (by decide +kernel))
private def q229xRead29 : Source := (((Grid.aux66048.th.append 256 Grid.aux66304.th).append 512 (Grid.aux72192.th.append 256 Grid.aux72448.th)).append 1024 ((Grid.aux76800.th.append 256 Grid.aux78592.th).append 512 (Grid.aux84736.th.append 256 Grid.aux90880.th)))
private theorem q229xRead29Ok : q229xRead29.Valid 2048 Sample.th := (((Grid.certified66048.th.append Grid.certified66304.th).append (Grid.certified72192.th.append Grid.certified72448.th)).append ((Grid.certified76800.th.append Grid.certified78592.th).append (Grid.certified84736.th.append Grid.certified90880.th)))
private def q229xRead30 : Source := (q229xRead29.block 14 0x3f407f406f405f407f4046006f4046005f4046003f4027f01f4007f)
private theorem q229xRead30Ok : q229xRead30.Valid 14 Sample.th := (q229xRead29Ok.block (m:=14) (code:=0x3f407f406f405f407f4046006f4046005f4046003f4027f01f4007f) (by decide +kernel))
private def q229xRead31 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q229xRead31Ok : q229xRead31.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q229xRead32 : Source := (q229xRead31.block 14 0x2000800060004000800080006000600040004000200020000000000)
private theorem q229xRead32Ok : q229xRead32.Valid 14 Sample.v := (q229xRead31Ok.block (m:=14) (code:=0x2000800060004000800080006000600040004000200020000000000) (by decide +kernel))
private def q229xRead33 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q229xRead33Ok : q229xRead33.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q229xRead34 : Source := (q229xRead33.block 14 0x2000800060004000800080006000600040004000200020000000000)
private theorem q229xRead34Ok : q229xRead34.Valid 14 Sample.U := (q229xRead33Ok.block (m:=14) (code:=0x2000800060004000800080006000600040004000200020000000000) (by decide +kernel))
private def q229xRead35 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q229xRead35Ok : q229xRead35.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q229xRead36 : Source := (q229xRead35.block 14 0x2010801060104010801080106010601040104010201020100010001)
private theorem q229xRead36Ok : q229xRead36.Valid 14 Sample.U := (q229xRead35Ok.block (m:=14) (code:=0x2010801060104010801080106010601040104010201020100010001) (by decide +kernel))
private def q229xRead37 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q229xRead37Ok : q229xRead37.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q229xRead38 : Source := (q229xRead37.block 14 0x2000800060004000800080006000600040004000200020000000000)
private theorem q229xRead38Ok : q229xRead38.Valid 14 Sample.U := (q229xRead37Ok.block (m:=14) (code:=0x2000800060004000800080006000600040004000200020000000000) (by decide +kernel))
private def q229xRead39 : Source := (q229xRead37.block 14 0x2010801060104010801080106010601040104010201020100010001)
private theorem q229xRead39Ok : q229xRead39.Valid 14 Sample.U := (q229xRead37Ok.block (m:=14) (code:=0x2010801060104010801080106010601040104010201020100010001) (by decide +kernel))
private def q229xRead40 : Source := (Grid.page0.discount.pull 14 0x2a150a8542a118a8462a118a8462a118)
private theorem q229xRead40Ok : q229xRead40.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x2a150a8542a118a8462a118a8462a118)
private def q229xRead41 : Source := (Grid.page0.discount.pull 14 0x5c4020100a04028100a04028100a040)
private theorem q229xRead41Ok : q229xRead41.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x5c4020100a04028100a04028100a040)
def q229xInput : Cubes := ⟨⟨⟨packedWord(14,43,288248518093570048,0xc0000000006000000000090000000000c000000000300000000006000000000090000000001200000000018000000000300000000003000000000060000000000000000000000000000000),true⟩,⟨packedWord(14,43,288250167361011712,0xc0000000006000000000090000000000c000000000300000000006000000000090000000001200000000018000000000300000000003000000000060000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(14,33,288230398141944299,0x28f5c28f600000000a3d70a3d8000000028f5c28f600000000a3d70a3d8000000028f5c28f600000000),true⟩,⟨packedWord(14,33,288230403639502438,0x28f5c28f947ae147ca3d70a3e51eb851f28f5c28f800000000a3d70a3e0000000028f5c28f800000000a3d70a3e0000000028f5c28f800000000),true⟩⟩,⟨⟨packedWord(14,49,288643758164017152,0x2edf00000000176f800000000bb7c000000005dbe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(14,50,289056040664694784,0xbb7c000000002edf000000000bb7c000000002edf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(14,40,288230376151711744,0xc000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000),true⟩,⟨packedWord(14,0,288231475663339520,0x0),true⟩⟩⟩
def q229xLeaf : LeafData := ⟨⟨⟨q229xRead2,q229xRead4⟩,⟨⟨packedWord(14,32,288230387157565440,0xa000000000000000a000000000000000a000000000000000a000000000000000a000000000000000),true⟩,⟨q229xRead5,q229xRead6⟩⟩,⟨⟨packedWord(14,37,288232303786721280,0x17500000000000000005d400000000000000017500000000000000005d40000000000000001750000000),true⟩,⟨q229xRead7,q229xRead8⟩⟩,⟨packedWord(14,43,288267026539303477,0x6aaaaaab04b00000000001aaaaaaac12c00000000006aaaaaab04b00000000001aaaaaaac12c00000000006aaaaaab04b),packedWord(14,44,288274356616823425,0xa0000000294a0000000294a0000000294a000000029400000000000a000000029400000000000a000000029400000000000a000000029400000000000a000000029400000000000a0000000294)⟩,⟨q229xRead10,q229xRead12⟩,⟨⟨q229xRead14,⟨q229xRead16,q229xRead17⟩⟩,⟨q229xRead19,⟨q229xRead21,q229xRead22⟩⟩⟩,⟨q229xRead24,q229xRead26⟩,⟨q229xRead28,q229xRead30⟩,⟨⟨packedWord(14,28,288231475663339520,0x865dd7c00043e9005540b06b05be0000000000000000000040000000000005c0000002000073c000002b00091590000362),packedWord(14,41,288231476301016317,0x30860e24afb843071257dc2183892bee10c1c495f70860e24afa0000000000c2183892be80b77d461bf0860e24afa4dfc150b4fc2183892bec0909fe2aef0860e24afb02427f8abb)⟩,⟨packedWord(14,44,288250266886582508,0xacbb4ef8790acbb4ef8790acbb4ef8790acbb4ef8790acbb4ef879188fc5245cc0acbb4ef879000000000000acbb4ef8798df1ab560180acbb4ef8795517a18dafb0acbb4ef8795517a18dafb),packedWord(14,45,288257922292218584,0x30c64c93a34b8f0ce16c90ec759a3c5cb2e348ab4c1341de4d1c50c64011cf7222f3779325c8c70000000000001de4a4244d258f2658004a4778ff3d968e63c956368bf9de10fd8dab58f20e160fb4)⟩,⟨packedWord(14,30,288230377140177801,0x3bc1f6d400000001109f51492ef3fd716b98bdc5ae62f716b98bdc5ae62f716b98bdc5ae62f859d4015c5ae62fa7b56511c5ae62f),packedWord(14,31,288230377615897017,0x2b85228b570a4516ae148a2d5c29145ab85228b570a4516ae148a2d5c29145ab85228b570a4516)⟩,⟨packedWord(14,40,288230376151711744,0xfd8023fa380000000000feea50a3b3000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(14,42,288238827596835956,0xeb65f6f2e627f4fe735b851790a82aa50116295eda4d2b4d79c150116295eda4d2b4d79c150116295eda4d2b4d79c140354a2834e4d2b4d79c1282f9cabeb64d2b4d79c1),true⟩⟩⟩,⟨⟨q229xRead32,none⟩,⟨⟨q229xRead34,q229xRead36⟩,⟨q229xRead38,q229xRead39⟩,q229xRead40,q229xRead41,⟨packedWord(14,15,288231475663339561,0x737800001220c6000000000122024418c03181cde39be0a04140),packedWord(14,17,288231475663339708,0x815e000001438377800000000014380a1c1bbc0dde2057902be48dd246e)⟩,⟨packedWord(14,24,288233595896593250,0x823791ab4639a972d7a1d345ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000000000),packedWord(14,24,288233595898478960,0x82379bab4647a972e4a1d351ab4647ab4647a972e4a972e4a1d351a1d35182379b82379b000000000000)⟩,⟨packedWord(14,22,288233595905127318,0x7e6f1697ee8a43b4e73b60a5fba297ee8a43b4e90ed39ced8273b607e6f15f9bc500000000000),packedWord(14,22,288233595907013038,0x7e6f2297eeba43b5a73b63a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc800000000000)⟩⟩,⟨⟨packedWord(14,30,288230377140177801,0x3bc1f6d400000001109f51492ef3fd716b98bdc5ae62f716b98bdc5ae62f716b98bdc5ae62f859d4015c5ae62fa7b56511c5ae62f),packedWord(14,31,288230377615897017,0x2b85228b570a4516ae148a2d5c29145ab85228b570a4516ae148a2d5c29145ab85228b570a4516),packedWord(14,30,288230377331901871,0x26a4f8a000000000bcd0d18628a65fb7ddbec2df76fb0b7ddbec2df76fb0b7ddbec2df76fb0c975fc5edf76fb0e5b3959edf76fb0),packedWord(14,30,288230377331901872,0x26a4f8a000000000bcd0d18628a65fb7ddbec2df76fb0b7ddbec2df76fb0b7ddbec2df76fb0c975fc5edf76fb0e5b3959edf76fb0)⟩,⟨packedWord(14,34,288230423448990935,0xa92d488c000000000309ce7e05a1b72941000000001ef3531ed309ce7e05ef3531ed686dca505ef3531eda92d488c2b5c5971ef530005d3e8eb91e9),packedWord(14,36,288230444790752107,0x8a2ce667ee1160a1808a2ce667ee1160a1808a2ce667ee1160a1808a2ce667ee1160a1808a2ce667ee1160a180),packedWord(14,35,288230432155557095,0xd809d7658000000001092b51384508c4d793d805d7c5ad5c76dd4f60175f16b571db753d805d7c5ad5c76dd60fa6b2876b571db75f441b1455ad5c76dd),packedWord(14,35,288230432155557096,0xd809d7658000000001092b51384508c4d793d805d7c5ad5c76dd4f60175f16b571db753d805d7c5ad5c76dd60fa6b2876b571db75f441b1455ad5c76dd)⟩,⟨packedWord(14,19,288231475662889226,0x2ab3d6da94d96d5a1d836d4a6da94d96d5b2dab43b068760aacf5559e8000000000),packedWord(14,17,288231475663239051,0x261cd8780c20d5d3c30f018780c20d6106ae9e174f098734c39800000000),packedWord(14,18,288231475663126820,0xa15e33cd2cd69b1584cf34b3cd2cd69b35a6c56131584a15e28578000000000),packedWord(14,18,288231475663126821,0xa15e33cd2cd69b1584cf34b3cd2cd69b35a6c56131584a15e28578000000000)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨packedWord(14,26,288231475606985299,0x9e4a76f58b925d3ac8db2505cad67048f59c123d495d0f525743cc44f1b3113c6a9a09fa9c045c1cee4f4000000),packedWord(14,23,288231475657043961,0x1aa088df97c4bbdcdd5a123afe9e95fd3d2bdfdbd7bfb7ada455db48ab95427d2a84f800000000000),packedWord(14,25,288231475643365469,0x19bd3532ef53d95b57fc66e37a5f2e872f974396b3534b59a9a433a31219d1877a025bb3178c36aa94000000),packedWord(14,25,288231475643365470,0x19bd3532ef53d95b57fc66e37a5f2e872f974396b3534b59a9a433a31219d1877a025bb3178c36aa94000000)⟩⟩,⟨packedWord(14,24,288233595896593250,0x823791ab4639a972d7a1d345ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000000000),packedWord(14,22,288233595907013038,0x7e6f2297eeba43b5a73b63a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc800000000000),packedWord(14,23,288233595903250502,0x201b23d4608aa6f7833efe76a304554608aa6f7834def067dfcecfbf9d806c8f00d91c00000000000),packedWord(14,23,288233595903250503,0x201b23d4608aa6f7833efe76a304554608aa6f7834def067dfcecfbf9d806c8f00d91c00000000000)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨⟨packedWord(14,43,288267026539303477,0x6aaaaaab04b00000000001aaaaaaac12c00000000006aaaaaab04b00000000001aaaaaaac12c00000000006aaaaaab04b),packedWord(14,44,288274356616823425,0xa0000000294a0000000294a0000000294a000000029400000000000a000000029400000000000a000000029400000000000a000000029400000000000a000000029400000000000a0000000294),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q229xLeafValid : q229xLeaf.Valid 14 := ⟨⟨⟨q229xRead2Ok,q229xRead4Ok⟩,⟨q229xRead5Ok,q229xRead6Ok⟩,⟨q229xRead7Ok,q229xRead8Ok⟩,⟨q229xRead10Ok,q229xRead12Ok⟩,⟨⟨q229xRead14Ok,⟨q229xRead16Ok,q229xRead17Ok⟩⟩,⟨q229xRead19Ok,⟨q229xRead21Ok,q229xRead22Ok⟩⟩⟩,⟨q229xRead24Ok,q229xRead26Ok⟩,⟨q229xRead28Ok,q229xRead30Ok⟩⟩,⟨⟨q229xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q229xRead34Ok,q229xRead36Ok⟩,⟨q229xRead38Ok,q229xRead39Ok⟩,q229xRead40Ok,q229xRead41Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q229xCheck : Wide.crossing q229xLeaf 14 pMiddleThree .long q229xInput = true := by decide +kernel
theorem q229xDone  : Solved pMiddleThree .long 1 14 q229xInput := Wide.crossing_correct q229xLeafValid q229xCheck
end FreeOrder.FullInfo.Packed.GenThreeLong
