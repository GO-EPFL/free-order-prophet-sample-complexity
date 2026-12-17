import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page41
import FreeOrder.FullInfo.AuxGrid.Page46
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile63488
import FreeOrder.FullInfo.HighGrid.Tile67584
import FreeOrder.FullInfo.HighGrid.Tile68096
import FreeOrder.FullInfo.HighGrid.Tile71168
import FreeOrder.FullInfo.HighGrid.Tile74240
import FreeOrder.FullInfo.HighGrid.Tile79360
import FreeOrder.FullInfo.HighGrid.Tile80384
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile86528
import FreeOrder.FullInfo.HighGrid.Tile92672
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page16
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page27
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
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q67xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q67xRead1Ok : q67xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q67xRead2 : Source := (q67xRead1.block 17 0x8000600080006000400020000000800080006000600040004000200020000000000)
private theorem q67xRead2Ok : q67xRead2.Valid 17 Sample.v := (q67xRead1Ok.block (m:=17) (code:=0x8000600080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q67xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q67xRead3Ok : q67xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q67xRead4 : Source := (q67xRead3.block 17 0x8000600080006000400020000000800080006000600040004000200020000000000)
private theorem q67xRead4Ok : q67xRead4.Valid 17 Sample.v := (q67xRead3Ok.block (m:=17) (code:=0x8000600080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q67xRead5 : Source := (Grid.page0.discount.pull 17 0x73399cce673399cd0673419cd0673419cd0673)
private theorem q67xRead5Ok : q67xRead5.Valid 17 Sample.v :=
  (Grid.verified0.1.pullFull 17 0x73399cce673399cd0673419cd0673419cd0673)
private def q67xRead6 : Source := (Grid.page0.discount.pull 17 0x743a1d0e8743a1d10874421d10874421d10874)
private theorem q67xRead6Ok : q67xRead6.Valid 17 Sample.v :=
  (Grid.verified0.1.pullFull 17 0x743a1d0e8743a1d10874421d10874421d10874)
private def q67xRead7 : Source := (Grid.page5632.discount.append 512 Grid.page5120.discount)
private theorem q67xRead7Ok : q67xRead7.Valid 1024 Sample.v := (Grid.verified5632.1.append Grid.verified5120.1)
private def q67xRead8 : Source := (q67xRead7.block 17 0x3630363036303630363036303630363003e0363003e0363003e0363003e0363003e)
private theorem q67xRead8Ok : q67xRead8.Valid 17 Sample.v := (q67xRead7Ok.block (m:=17) (code:=0x3630363036303630363036303630363003e0363003e0363003e0363003e0363003e) (by decide +kernel))
private def q67xRead9 : Source := (q67xRead7.block 17 0x3640364036403640364036403640364003f0364003f0364003f0364003f0364003f)
private theorem q67xRead9Ok : q67xRead9.Valid 17 Sample.v := (q67xRead7Ok.block (m:=17) (code:=0x3640364036403640364036403640364003f0364003f0364003f0364003f0364003f) (by decide +kernel))
private def q67xRead10 : Source := (((Grid.page0.discount.append 512 Grid.page2048.discount).append 1024 (Grid.page8192.discount.append 512 Grid.page14336.discount)).append 2048 ((Grid.page6144.discount.append 512 Grid.page20480.discount).append 1024 Grid.page12288.discount))
private theorem q67xRead10Ok : q67xRead10.Valid 3584 Sample.v := (((Grid.verified0.1.append Grid.verified2048.1).append (Grid.verified8192.1.append Grid.verified14336.1)).append ((Grid.verified6144.1.append Grid.verified20480.1).append Grid.verified12288.1))
private def q67xRead11 : Source := (q67xRead10.block 17 0xc6b0a08086b0608006b04080000020800000000)
private theorem q67xRead11Ok : q67xRead11.Valid 17 Sample.v := (q67xRead10Ok.block (m:=17) (code:=0xc6b0a08086b0608006b04080000020800000000) (by decide +kernel))
private def q67xRead12 : Source := ((((Grid.page31232.discount.append 512 Grid.page25600.discount).append 1024 (Grid.page37376.discount.append 512 Grid.page31744.discount)).append 2048 ((Grid.page43520.discount.append 512 Grid.page37888.discount).append 1024 (Grid.page49664.discount.append 512 Grid.page44032.discount))).append 4096 (((Grid.page55808.discount.append 512 Grid.page50176.discount).append 1024 (Grid.page9728.discount.append 512 Grid.page15872.discount)).append 2048 ((Grid.page22016.discount.append 512 Grid.page28160.discount).append 1024 (Grid.page34304.discount.append 512 Grid.page7168.discount))))
private theorem q67xRead12Ok : q67xRead12.Valid 8192 Sample.v := ((((Grid.verified31232.1.append Grid.verified25600.1).append (Grid.verified37376.1.append Grid.verified31744.1)).append ((Grid.verified43520.1.append Grid.verified37888.1).append (Grid.verified49664.1.append Grid.verified44032.1))).append (((Grid.verified55808.1.append Grid.verified50176.1).append (Grid.verified9728.1.append Grid.verified15872.1)).append ((Grid.verified22016.1.append Grid.verified28160.1).append (Grid.verified34304.1.append Grid.verified7168.1))))
private def q67xRead13 : Source := ((q67xRead12.block 16 0x1f251da41ba419a417a415a4130610220f060c220b0608220706042203060022).append 16 (Grid.page13312.discount.block 1 0x125))
private theorem q67xRead13Ok : q67xRead13.Valid 17 Sample.v := ((q67xRead12Ok.block (m:=16) (code:=0x1f251da41ba419a417a415a4130610220f060c220b0608220706042203060022) (by decide +kernel)).append (Grid.verified13312.1.block (m:=1) (code:=0x125) (by decide +kernel)))
private def q67xRead14 : Source := ((Grid.aux42240.phi.append 256 Grid.aux47616.phi).append 512 (Grid.aux63488.phi.append 256 Grid.aux84480.phi))
private theorem q67xRead14Ok : q67xRead14.Valid 1024 Sample.phi := ((Grid.certified42240.phi.append Grid.certified47616.phi).append (Grid.certified63488.phi.append Grid.certified84480.phi))
private def q67xRead15 : Source := (q67xRead14.block 17 0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd)
private theorem q67xRead15Ok : q67xRead15.Valid 17 Sample.phi := (q67xRead14Ok.block (m:=17) (code:=0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd) (by decide +kernel))
private def q67xRead16 : Source := ((Grid.aux42240.dphi.append 256 Grid.aux47616.dphi).append 512 (Grid.aux63488.dphi.append 256 Grid.aux84480.dphi))
private theorem q67xRead16Ok : q67xRead16.Valid 1024 Sample.dphi := ((Grid.certified42240.dphi.append Grid.certified47616.dphi).append (Grid.certified63488.dphi.append Grid.certified84480.dphi))
private def q67xRead17 : Source := (q67xRead16.block 17 0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd)
private theorem q67xRead17Ok : q67xRead17.Valid 17 Sample.dphi := (q67xRead16Ok.block (m:=17) (code:=0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd) (by decide +kernel))
private def q67xRead18 : Source := (q67xRead16.block 17 0x3db03db025c025c025c025c025c01fa00de01fa00de01fa00de01fa00de01fa00de)
private theorem q67xRead18Ok : q67xRead18.Valid 17 Sample.dphi := (q67xRead16Ok.block (m:=17) (code:=0x3db03db025c025c025c025c025c01fa00de01fa00de01fa00de01fa00de01fa00de) (by decide +kernel))
private def q67xRead19 : Source := (((Grid.aux67840.phi.append 256 Grid.aux68096.phi).append 512 (Grid.aux71424.phi.append 256 Grid.aux74240.phi)).append 1024 ((Grid.aux79616.phi.append 256 Grid.aux80384.phi).append 512 (Grid.aux86528.phi.append 256 Grid.aux92672.phi)))
private theorem q67xRead19Ok : q67xRead19.Valid 2048 Sample.phi := (((Grid.certified67840.phi.append Grid.certified68096.phi).append (Grid.certified71424.phi.append Grid.certified74240.phi)).append ((Grid.certified79616.phi.append Grid.certified80384.phi).append (Grid.certified86528.phi.append Grid.certified92672.phi)))
private def q67xRead20 : Source := (q67xRead19.block 17 0x79d069d079d069d059d039d019d049402f7049402f7049402f7039d02f7019d00c2)
private theorem q67xRead20Ok : q67xRead20.Valid 17 Sample.phi := (q67xRead19Ok.block (m:=17) (code:=0x79d069d079d069d059d039d019d049402f7049402f7049402f7039d02f7019d00c2) (by decide +kernel))
private def q67xRead21 : Source := (((Grid.aux67840.dphi.append 256 Grid.aux68096.dphi).append 512 (Grid.aux71424.dphi.append 256 Grid.aux74240.dphi)).append 1024 ((Grid.aux79616.dphi.append 256 Grid.aux80384.dphi).append 512 (Grid.aux86528.dphi.append 256 Grid.aux92672.dphi)))
private theorem q67xRead21Ok : q67xRead21.Valid 2048 Sample.dphi := (((Grid.certified67840.dphi.append Grid.certified68096.dphi).append (Grid.certified71424.dphi.append Grid.certified74240.dphi)).append ((Grid.certified79616.dphi.append Grid.certified80384.dphi).append (Grid.certified86528.dphi.append Grid.certified92672.dphi)))
private def q67xRead22 : Source := (q67xRead21.block 17 0x79d069d079d069d059d039d019d049402f7049402f7049402f7039d02f7019d00c2)
private theorem q67xRead22Ok : q67xRead22.Valid 17 Sample.dphi := (q67xRead21Ok.block (m:=17) (code:=0x79d069d079d069d059d039d019d049402f7049402f7049402f7039d02f7019d00c2) (by decide +kernel))
private def q67xRead23 : Source := (q67xRead21.block 17 0x79e069e079e069e059e039e019e049502f8049502f8049502f8039e02f8019e00c3)
private theorem q67xRead23Ok : q67xRead23.Valid 17 Sample.dphi := (q67xRead21Ok.block (m:=17) (code:=0x79e069e079e069e059e039e019e049502f8049502f8049502f8039e02f8019e00c3) (by decide +kernel))
private def q67xRead24 : Source := ((Grid.aux42240.sinc.append 256 Grid.aux47616.sinc).append 512 (Grid.aux63488.sinc.append 256 Grid.aux84480.sinc))
private theorem q67xRead24Ok : q67xRead24.Valid 1024 Sample.sinc := ((Grid.certified42240.sinc.append Grid.certified47616.sinc).append (Grid.certified63488.sinc.append Grid.certified84480.sinc))
private def q67xRead25 : Source := (q67xRead24.block 17 0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd)
private theorem q67xRead25Ok : q67xRead25.Valid 17 Sample.sinc := (q67xRead24Ok.block (m:=17) (code:=0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd) (by decide +kernel))
private def q67xRead26 : Source := (((Grid.aux67840.sinc.append 256 Grid.aux68096.sinc).append 512 (Grid.aux71424.sinc.append 256 Grid.aux74240.sinc)).append 1024 ((Grid.aux79616.sinc.append 256 Grid.aux80384.sinc).append 512 (Grid.aux86528.sinc.append 256 Grid.aux92672.sinc)))
private theorem q67xRead26Ok : q67xRead26.Valid 2048 Sample.sinc := (((Grid.certified67840.sinc.append Grid.certified68096.sinc).append (Grid.certified71424.sinc.append Grid.certified74240.sinc)).append ((Grid.certified79616.sinc.append Grid.certified80384.sinc).append (Grid.certified86528.sinc.append Grid.certified92672.sinc)))
private def q67xRead27 : Source := (q67xRead26.block 17 0x79e069e079e069e059e039e019e049502f8049502f8049502f8039e02f8019e00c3)
private theorem q67xRead27Ok : q67xRead27.Valid 17 Sample.sinc := (q67xRead26Ok.block (m:=17) (code:=0x79e069e079e069e059e039e019e049502f8049502f8049502f8039e02f8019e00c3) (by decide +kernel))
private def q67xRead28 : Source := ((Grid.aux42240.th.append 256 Grid.aux47616.th).append 512 (Grid.aux63488.th.append 256 Grid.aux84480.th))
private theorem q67xRead28Ok : q67xRead28.Valid 1024 Sample.th := ((Grid.certified42240.th.append Grid.certified47616.th).append (Grid.certified63488.th.append Grid.certified84480.th))
private def q67xRead29 : Source := (q67xRead28.block 17 0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd)
private theorem q67xRead29Ok : q67xRead29.Valid 17 Sample.th := (q67xRead28Ok.block (m:=17) (code:=0x3da03da025b025b025b025b025b01f900dd01f900dd01f900dd01f900dd01f900dd) (by decide +kernel))
private def q67xRead30 : Source := (((Grid.aux67840.th.append 256 Grid.aux68096.th).append 512 (Grid.aux71424.th.append 256 Grid.aux74240.th)).append 1024 ((Grid.aux79616.th.append 256 Grid.aux80384.th).append 512 (Grid.aux86528.th.append 256 Grid.aux92672.th)))
private theorem q67xRead30Ok : q67xRead30.Valid 2048 Sample.th := (((Grid.certified67840.th.append Grid.certified68096.th).append (Grid.certified71424.th.append Grid.certified74240.th)).append ((Grid.certified79616.th.append Grid.certified80384.th).append (Grid.certified86528.th.append Grid.certified92672.th)))
private def q67xRead31 : Source := (q67xRead30.block 17 0x79e069e079e069e059e039e019e049502f8049502f8049502f8039e02f8019e00c3)
private theorem q67xRead31Ok : q67xRead31.Valid 17 Sample.th := (q67xRead30Ok.block (m:=17) (code:=0x79e069e079e069e059e039e019e049502f8049502f8049502f8039e02f8019e00c3) (by decide +kernel))
private def q67xRead32 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q67xRead32Ok : q67xRead32.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q67xRead33 : Source := (q67xRead32.block 17 0x8000600080006000400020000000800080006000600040004000200020000000000)
private theorem q67xRead33Ok : q67xRead33.Valid 17 Sample.v := (q67xRead32Ok.block (m:=17) (code:=0x8000600080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q67xRead34 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q67xRead34Ok : q67xRead34.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q67xRead35 : Source := (q67xRead34.block 17 0x8000600080006000400020000000800080006000600040004000200020000000000)
private theorem q67xRead35Ok : q67xRead35.Valid 17 Sample.U := (q67xRead34Ok.block (m:=17) (code:=0x8000600080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q67xRead36 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q67xRead36Ok : q67xRead36.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q67xRead37 : Source := (q67xRead36.block 17 0x8010601080106010401020100010801080106010601040104010201020100010001)
private theorem q67xRead37Ok : q67xRead37.Valid 17 Sample.U := (q67xRead36Ok.block (m:=17) (code:=0x8010601080106010401020100010801080106010601040104010201020100010001) (by decide +kernel))
private def q67xRead38 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q67xRead38Ok : q67xRead38.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q67xRead39 : Source := (q67xRead38.block 17 0x8000600080006000400020000000800080006000600040004000200020000000000)
private theorem q67xRead39Ok : q67xRead39.Valid 17 Sample.U := (q67xRead38Ok.block (m:=17) (code:=0x8000600080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q67xRead40 : Source := (q67xRead38.block 17 0x8010601080106010401020100010801080106010601040104010201020100010001)
private theorem q67xRead40Ok : q67xRead40.Valid 17 Sample.U := (q67xRead38Ok.block (m:=17) (code:=0x8010601080106010401020100010801080106010601040104010201020100010001) (by decide +kernel))
private def q67xRead41 : Source := (((Grid.page3584.discount.pull 15 0x6d3694e5a04f5cf8d73e35cf8d73e298f8).append 15 (Grid.page3072.discount.slice 445 1)).append 16 (Grid.page3584.discount.slice 57 1))
private theorem q67xRead41Ok : q67xRead41.Valid 17 Sample.v :=
  (((Grid.verified3584.1.pullFull 15 0x6d3694e5a04f5cf8d73e35cf8d73e298f8).append (Grid.verified3072.1.slice (i:=445) (m:=1) (by decide +kernel))).append (Grid.verified3584.1.slice (i:=57) (m:=1) (by decide +kernel)))
private def q67xRead42 : Source := (((Grid.page0.discount.pull 15 0x3d9ecf67b63a2af68abda2af68abda2af6).append 15 (Grid.page512.discount.slice 294 1)).append 16 (Grid.page0.discount.slice 246 1))
private theorem q67xRead42Ok : q67xRead42.Valid 17 Sample.v :=
  (((Grid.verified0.1.pullFull 15 0x3d9ecf67b63a2af68abda2af68abda2af6).append (Grid.verified512.1.slice (i:=294) (m:=1) (by decide +kernel))).append (Grid.verified0.1.slice (i:=246) (m:=1) (by decide +kernel)))
def q67xInput : Cubes := ⟨⟨⟨packedWord(17,43,288248518093570048,0x600000000009000000000180000000002400000000030000000000300000000000000000000300000000006000000000090000000001200000000018000000000300000000003000000000060000000000000000000000000000000),true⟩,⟨packedWord(17,43,288250167361011712,0x600000000009000000000180000000002400000000030000000000300000000000000000000300000000006000000000090000000001200000000018000000000300000000003000000000060000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(17,33,288230436624851271,0x39581062600000000e56041898000000039581062600000000e56041898000000039581062600000000),true⟩,⟨packedWord(17,33,288230444321432666,0x1cac08313e5604189f2b020c4f95810627cac08313e5604189f2b020c4f9581062600000000e56041898000000039581062600000000e56041898000000039581062600000000),true⟩⟩,⟨⟨packedWord(17,48,288437616913678336,0xbb7c00000000bb7c000000005dbe000000005dbe000000005dbe000000005dbe000000005dbe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(17,49,288540687538847744,0x1d4b600000000ea5b00000000176f800000000bb7c000000005dbe000000002edf00000000176f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(17,0,288231475663339520,0x0),true⟩,⟨packedWord(17,0,288256764430778368,0x0),true⟩⟩⟩
def q67xLeaf : LeafData := ⟨⟨⟨q67xRead2,q67xRead4⟩,⟨⟨packedWord(17,33,288230407021789184,0x20000000000000000800000000000000020000000000000000800000000000000020000000000000000),true⟩,⟨q67xRead5,q67xRead6⟩⟩,⟨⟨packedWord(17,36,288231845835833344,0xdb0000000000000000db0000000000000000db0000000000000000db0000000000000000db0000000),true⟩,⟨q67xRead8,q67xRead9⟩⟩,⟨packedWord(17,41,288246311102838836,0x1a2e328186d000000000068b8ca061b40000000001a2e328186d000000000068b8ca061b40000000001a2e328186d),packedWord(17,42,288248110210224290,0x20d8360d8f98360d8363e60d8360d8f98360d8363e60d8360d8f98360d8363e60d8360d8f9000000000020d8360d8f9000000000020d8360d8f9000000000020d8360d8f9000000000020d8360d8f9000000000020d8360d8f9)⟩,⟨q67xRead11,q67xRead13⟩,⟨⟨q67xRead15,⟨q67xRead17,q67xRead18⟩⟩,⟨q67xRead20,⟨q67xRead22,q67xRead23⟩⟩⟩,⟨q67xRead25,q67xRead27⟩,⟨q67xRead29,q67xRead31⟩,⟨⟨packedWord(17,14,288231475663339520,0x5800106f001f8ba027e00032190000000),packedWord(17,45,288231475663339520,0x134eea77800002f6bfd4006585625d18000ee5435ba4ef4980f3b0004c1df8fbe00000000000025046e79aa00000000000000000000000)⟩,⟨packedWord(17,43,288236946791975949,0x14539df2fd828a73be5fb0514e77cbf60a29cef97ec14539df2fd828a73be5fb0514e77cbf60855968a7e6225db40d986000000000007d89ec454d4aed73074ba13258b8fe3428a73be5fb1048cfdb9220a29cef97ec216ab733c02),packedWord(17,44,288239277636331402,0x973df627c6f78df71209afa1509e8151fa11ab98a437a02a24623a39c06c38f9e28ad85c39564017c926cf9e11f9ddd703a0000000000011f1ac0144b8081f23ded1114e0bada53806d381b189a1581214f1b80107c7fd54a13c154e95f)⟩,⟨packedWord(17,31,288230378820037154,0x168b99363d1232b07a246561843e13d4ecea50ce511efd64953ff1492a7fe29254ffc524a9ff8a4953ff1492a7fe29254ffc524a9ff8aa6629b6492a7fe2),packedWord(17,32,288230379076187855,0x39e5f33639e5f33639e5f33639e5f33639e5f336ad63366bad63366bad63366bad63366bad63366bad63366bad63366bad63366bad63366bad63366b)⟩,⟨packedWord(17,40,288230376151711744,0xf83aa27cbbf8ddb6c54ffe0207078af8f93a208a0000000000fb2980a95b0000000000000000000000000000000000000000),true⟩,⟨packedWord(17,40,288235119159966147,0x267732b61b00000000009b972a9ea39b972a9ea37c480e3ab84c7d9c05eb1aaea7359299c1a11cd5e762ce885f99c1a11cd5e762ce885f99c1a11cd5e762ce885f99c1a11cd5e762ce885f7b61ea63efe762ce885f),true⟩⟩⟩,⟨⟨q67xRead33,none⟩,⟨⟨q67xRead35,q67xRead37⟩,⟨q67xRead39,q67xRead40⟩,q67xRead41,q67xRead42,⟨packedWord(17,15,288231475663339561,0x122000004883181cdf050000000000122024418c03181cde39be0a04140),packedWord(17,17,288231475663339708,0x14380000050e0dde2057c91b800000000014380a1c1bbc0dde2057902be48dd246e)⟩,⟨packedWord(17,24,288233595896593250,0xab4639a972d7ab4639a972d7a1d345823791000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000000000),packedWord(17,24,288233595898478960,0xab4647a972e4ab4647a972e4a1d35182379b000000ab4647ab4647a972e4a972e4a1d351a1d35182379b82379b000000000000)⟩,⟨packedWord(17,22,288233595905127318,0x297ee8a43b4e97ee8a43b4e73b607e6f1400000a5fba297ee8a43b4e90ed39ced8273b607e6f15f9bc500000000000),packedWord(17,22,288233595907013038,0x297eeba43b5a97eeba43b5a73b637e6f2000000a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc800000000000)⟩⟩,⟨⟨packedWord(17,31,288230378820037154,0x168b99363d1232b07a246561843e13d4ecea50ce511efd64953ff1492a7fe29254ffc524a9ff8a4953ff1492a7fe29254ffc524a9ff8aa6629b6492a7fe2),packedWord(17,32,288230379076187855,0x39e5f33639e5f33639e5f33639e5f33639e5f336ad63366bad63366bad63366bad63366bad63366bad63366bad63366bad63366bad63366bad63366b),packedWord(17,31,288230378942246644,0xbecf472833d0c49067a189268dc9ec5f5aaf1ae69a5b9781032e7f02065cfe040cb9fc081973f81032e7f02065cfe040cb9fc081973fc29a5eff02065cf),packedWord(17,31,288230378942246645,0xbecf472833d0c49067a189268dc9ec5f5aaf1ae69a5b9781032e7f02065cfe040cb9fc081973f81032e7f02065cfe040cb9fc081973fc29a5eff02065cf)⟩,⟨packedWord(17,34,288230422616500264,0x2edc1b160000000002edc1b161921773b4a29640913acc4b7c16bde9707b0557e2fc6bde9707b0557e2fc6bde9707b0557e2fca296409130557e2fceb312df07b8089629),packedWord(17,36,288230426871213679,0x3af5c87c73af5c87c73af5c87c73af5c87c73af5c87c785ee1102bab6869b9e85ee1102bab6869b9e85ee1102bab6869b9e85ee1102bab6869b9e85ee1102bab6869b9e),packedWord(17,35,288230424650721619,0xc5cf4ca82ac5585c4558ab0b8a7a055c4661c5c448eebd5d809e26be9e01e0ad927f289afa780782b649fca26be9e01e0ad927f289afa780782b649fca5dd6dd0fe0ad927f2),packedWord(17,35,288230424650721620,0xc5cf4ca82ac5585c4558ab0b8a7a055c4661c5c448eebd5d809e26be9e01e0ad927f289afa780782b649fca26be9e01e0ad927f289afa780782b649fca5dd6dd0fe0ad927f2)⟩,⟨packedWord(17,19,288231475662889226,0x6da94d96d5b6a5365b568760aacf4000036d4a6da94d96d5b2dab43b068760aacf5559e8000000000),packedWord(17,17,288231475663239051,0x18780c20d61e03083574f09873000030f018780c20d6106ae9e174f098734c39800000000),packedWord(17,18,288231475663126820,0x33cd2cd69b3cd2cd69b1584a15e00000cf34b3cd2cd69b35a6c56131584a15e28578000000000),packedWord(17,18,288231475663126821,0x33cd2cd69b3cd2cd69b1584a15e00000cf34b3cd2cd69b35a6c56131584a15e28578000000000)⟩,⟨packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩,⟨packedWord(17,25,288231475640602421,0x159c3cbab059cd6778a2ac4feb468dea8347338000002b445455a22a2abacad55d656a95b1e74ad8f38969a444b4d204e570a17c0cd),packedWord(17,23,288231475658613658,0x47e0318e167b1fbcd23a7acc48611700b540000023ff1c47fe388f26eb1e4dd62db8c45b7187abb6cf576d8bf9d317f3a6),packedWord(17,24,288231475652967015,0x9d90fe9bfda99da5ae9c4c6295a97d794f740000009dcf6d9dcf6d9cdc4b9cdc4b97efda97efda81dd7f81dd7f229ac81ef6a1),packedWord(17,24,288231475652967016,0x9d90fe9bfda99da5ae9c4c6295a97d794f740000009dcf6d9dcf6d9cdc4b9cdc4b97efda97efda81dd7f81dd7f229ac81ef6a1)⟩⟩,⟨packedWord(17,24,288233595896593250,0xab4639a972d7ab4639a972d7a1d345823791000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000000000),packedWord(17,22,288233595907013038,0x297eeba43b5a97eeba43b5a73b637e6f2000000a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc800000000000),packedWord(17,23,288233595903250502,0x54608aa6f78351822a9bde0cfbf9d806c8e000002a304554608aa6f7834def067dfcecfbf9d806c8f00d91c00000000000),packedWord(17,23,288233595903250503,0x54608aa6f78351822a9bde0cfbf9d806c8e000002a304554608aa6f7834def067dfcecfbf9d806c8f00d91c00000000000)⟩,⟨packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩,⟨⟨packedWord(17,41,288246311102838836,0x1a2e328186d000000000068b8ca061b40000000001a2e328186d000000000068b8ca061b40000000001a2e328186d),packedWord(17,42,288248110210224290,0x20d8360d8f98360d8363e60d8360d8f98360d8363e60d8360d8f98360d8363e60d8360d8f9000000000020d8360d8f9000000000020d8360d8f9000000000020d8360d8f9000000000020d8360d8f9000000000020d8360d8f9),packedWord(17,41,288247162588777102,0xdca2a3c6136e5151e309b728a8f184db945478c26dca2a3c6136e5151e309b728a8f184c0000000001d3abe2ce89000000000074eaf8b3a240000000001d3abe2ce89000000000074eaf8b3a240000000001d3abe2ce89),packedWord(17,41,288247162588777103,0xdca2a3c6136e5151e309b728a8f184db945478c26dca2a3c6136e5151e309b728a8f184c0000000001d3abe2ce89000000000074eaf8b3a240000000001d3abe2ce89000000000074eaf8b3a240000000001d3abe2ce89)⟩,⟨packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩,packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q67xLeafValid : q67xLeaf.Valid 17 := ⟨⟨⟨q67xRead2Ok,q67xRead4Ok⟩,⟨q67xRead5Ok,q67xRead6Ok⟩,⟨q67xRead8Ok,q67xRead9Ok⟩,⟨q67xRead11Ok,q67xRead13Ok⟩,⟨⟨q67xRead15Ok,⟨q67xRead17Ok,q67xRead18Ok⟩⟩,⟨q67xRead20Ok,⟨q67xRead22Ok,q67xRead23Ok⟩⟩⟩,⟨q67xRead25Ok,q67xRead27Ok⟩,⟨q67xRead29Ok,q67xRead31Ok⟩⟩,⟨⟨q67xRead33Ok,(by intro t ht; cases ht)⟩,⟨⟨q67xRead35Ok,q67xRead37Ok⟩,⟨q67xRead39Ok,q67xRead40Ok⟩,q67xRead41Ok,q67xRead42Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q67xCheck : Wide.direct q67xLeaf 17 pMidSix .post q67xInput = true := by decide +kernel
theorem q67xDone  : Solved pMidSix .post 1 17 q67xInput := Wide.direct_correct q67xLeafValid q67xCheck
end FreeOrder.FullInfo.Packed.GenSixPost
