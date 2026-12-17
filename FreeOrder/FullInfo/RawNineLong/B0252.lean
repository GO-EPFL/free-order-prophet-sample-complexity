import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page40
import FreeOrder.FullInfo.AuxGrid.Page46
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile61440
import FreeOrder.FullInfo.HighGrid.Tile63488
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.HighGrid.Tile69632
import FreeOrder.FullInfo.HighGrid.Tile75264
import FreeOrder.FullInfo.HighGrid.Tile75776
import FreeOrder.FullInfo.HighGrid.Tile80896
import FreeOrder.FullInfo.HighGrid.Tile81408
import FreeOrder.FullInfo.HighGrid.Tile81920
import FreeOrder.FullInfo.HighGrid.Tile88064
import FreeOrder.FullInfo.HighGrid.Tile94208
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page27
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.PriceGrid.Page31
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
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenRawNineLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q252xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 (Grid.page92160.discount.append 512 Grid.page61440.discount))
private theorem q252xRead1Ok : q252xRead1.Valid 3072 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append (Grid.verified92160.1.append Grid.verified61440.1))
private def q252xRead2 : Source := (q252xRead1.block 13 0x80006000a000800080006000600040004000200020000000000)
private theorem q252xRead2Ok : q252xRead2.Valid 13 Sample.v := (q252xRead1Ok.block (m:=13) (code:=0x80006000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q252xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 (Grid.page98304.discount.append 512 Grid.page67584.discount))
private theorem q252xRead3Ok : q252xRead3.Valid 3072 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append (Grid.verified98304.1.append Grid.verified67584.1))
private def q252xRead4 : Source := (q252xRead3.block 13 0x80006000a000800080006000600040004000200020000000000)
private theorem q252xRead4Ok : q252xRead4.Valid 13 Sample.v := (q252xRead3Ok.block (m:=13) (code:=0x80006000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q252xRead5 : Source := (Grid.page0.discount.pull 13 0xe572b95cae572b95cae58639618e5)
private theorem q252xRead5Ok : q252xRead5.Valid 13 Sample.v :=
  (Grid.verified0.1.pullFull 13 0xe572b95cae572b95cae58639618e5)
private def q252xRead6 : Source := (Grid.page0.discount.pull 13 0xe673399cce673399cce686b9a1ae6)
private theorem q252xRead6Ok : q252xRead6.Valid 13 Sample.v :=
  (Grid.verified0.1.pullFull 13 0xe673399cce673399cce686b9a1ae6)
private def q252xRead7 : Source := (((Grid.page4096.discount.slice 195 1).append 1 (Grid.page3584.discount.slice 442 1)).append 2 ((Grid.page4096.discount.slice 195 1).append 1 (Grid.page3584.discount.pull 10 0x375badd6eb75badd6eb75ba)))
private theorem q252xRead7Ok : q252xRead7.Valid 13 Sample.v :=
  (((Grid.verified4096.1.slice (i:=195) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=442) (m:=1) (by decide +kernel))).append ((Grid.verified4096.1.slice (i:=195) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.pullFull 10 0x375badd6eb75badd6eb75ba)))
private def q252xRead8 : Source := (((Grid.page4096.discount.slice 196 1).append 1 (Grid.page3584.discount.slice 443 1)).append 2 ((Grid.page4096.discount.slice 196 1).append 1 (Grid.page3584.discount.pull 10 0x377bbddeef77bbddeef77bb)))
private theorem q252xRead8Ok : q252xRead8.Valid 13 Sample.v :=
  (((Grid.verified4096.1.slice (i:=196) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=443) (m:=1) (by decide +kernel))).append ((Grid.verified4096.1.slice (i:=196) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.pullFull 10 0x377bbddeef77bbddeef77bb)))
private def q252xRead9 : Source := ((Grid.page0.discount.append 512 Grid.page4608.discount).append 1024 Grid.page10752.discount)
private theorem q252xRead9Ok : q252xRead9.Valid 1536 Sample.v := ((Grid.verified0.1.append Grid.verified4608.1).append Grid.verified10752.1)
private def q252xRead10 : Source := (q252xRead9.block 13 0x4c9000002c9000000000000000000000000)
private theorem q252xRead10Ok : q252xRead10.Valid 13 Sample.v := (q252xRead9Ok.block (m:=13) (code:=0x4c9000002c9000000000000000000000000) (by decide +kernel))
private def q252xRead11 : Source := ((((Grid.page32256.discount.append 512 Grid.page25600.discount).append 1024 (Grid.page38400.discount.append 512 Grid.page31744.discount)).append 2048 ((Grid.page44544.discount.append 512 Grid.page24064.discount).append 1024 (Grid.page50688.discount.append 512 Grid.page30208.discount))).append 4096 (((Grid.page56832.discount.append 512 Grid.page36352.discount).append 1024 (Grid.page26112.discount.append 512 Grid.page10240.discount)).append 2048 Grid.page16384.discount))
private theorem q252xRead11Ok : q252xRead11.Valid 6656 Sample.v := ((((Grid.verified32256.1.append Grid.verified25600.1).append (Grid.verified38400.1.append Grid.verified31744.1)).append ((Grid.verified44544.1.append Grid.verified24064.1).append (Grid.verified50688.1.append Grid.verified30208.1))).append (((Grid.verified56832.1.append Grid.verified36352.1).append (Grid.verified26112.1.append Grid.verified10240.1)).append Grid.verified16384.1))
private def q252xRead12 : Source := (q252xRead11.block 13 0x18541654155113d211510fd20d510bd20951078c0551038c0151)
private theorem q252xRead12Ok : q252xRead12.Valid 13 Sample.v := (q252xRead11Ok.block (m:=13) (code:=0x18541654155113d211510fd20d510bd20951078c0551038c0151) (by decide +kernel))
private def q252xRead13 : Source := ((Grid.aux40960.phi.append 256 Grid.aux47616.phi).append 512 (Grid.aux61440.phi.append 256 Grid.aux81664.phi))
private theorem q252xRead13Ok : q252xRead13.Valid 1024 Sample.phi := ((Grid.certified40960.phi.append Grid.certified47616.phi).append (Grid.certified61440.phi.append Grid.certified81664.phi))
private def q252xRead14 : Source := (q252xRead13.block 13 0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae)
private theorem q252xRead14Ok : q252xRead14.Valid 13 Sample.phi := (q252xRead13Ok.block (m:=13) (code:=0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae) (by decide +kernel))
private def q252xRead15 : Source := ((Grid.aux40960.dphi.append 256 Grid.aux47616.dphi).append 512 (Grid.aux61440.dphi.append 256 Grid.aux81664.dphi))
private theorem q252xRead15Ok : q252xRead15.Valid 1024 Sample.dphi := ((Grid.certified40960.dphi.append Grid.certified47616.dphi).append (Grid.certified61440.dphi.append Grid.certified81664.dphi))
private def q252xRead16 : Source := (q252xRead15.block 13 0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae)
private theorem q252xRead16Ok : q252xRead16.Valid 13 Sample.dphi := (q252xRead15Ok.block (m:=13) (code:=0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae) (by decide +kernel))
private def q252xRead17 : Source := (q252xRead15.block 13 0x3ac03ac00af022e00af022e00af022e00af017400af017400af)
private theorem q252xRead17Ok : q252xRead17.Valid 13 Sample.dphi := (q252xRead15Ok.block (m:=13) (code:=0x3ac03ac00af022e00af022e00af022e00af017400af017400af) (by decide +kernel))
private def q252xRead18 : Source := ((((Grid.aux69376.phi.append 256 Grid.aux69632.phi).append 512 (Grid.aux75520.phi.append 256 Grid.aux75776.phi)).append 1024 ((Grid.aux81152.phi.append 256 Grid.aux81920.phi).append 512 (Grid.aux88064.phi.append 256 Grid.aux94208.phi))).append 2048 Grid.aux63488.phi)
private theorem q252xRead18Ok : q252xRead18.Valid 2304 Sample.phi := ((((Grid.certified69376.phi.append Grid.certified69632.phi).append (Grid.certified75520.phi.append Grid.certified75776.phi)).append ((Grid.certified81152.phi.append Grid.certified81920.phi).append (Grid.certified88064.phi.append Grid.certified94208.phi))).append Grid.certified63488.phi)
private def q252xRead19 : Source := (q252xRead18.block 13 0x746064608460746043606460436054604360346023d0146003d)
private theorem q252xRead19Ok : q252xRead19.Valid 13 Sample.phi := (q252xRead18Ok.block (m:=13) (code:=0x746064608460746043606460436054604360346023d0146003d) (by decide +kernel))
private def q252xRead20 : Source := ((((Grid.aux69376.dphi.append 256 Grid.aux69632.dphi).append 512 (Grid.aux75520.dphi.append 256 Grid.aux75776.dphi)).append 1024 ((Grid.aux81152.dphi.append 256 Grid.aux81920.dphi).append 512 (Grid.aux88064.dphi.append 256 Grid.aux94208.dphi))).append 2048 Grid.aux63488.dphi)
private theorem q252xRead20Ok : q252xRead20.Valid 2304 Sample.dphi := ((((Grid.certified69376.dphi.append Grid.certified69632.dphi).append (Grid.certified75520.dphi.append Grid.certified75776.dphi)).append ((Grid.certified81152.dphi.append Grid.certified81920.dphi).append (Grid.certified88064.dphi.append Grid.certified94208.dphi))).append Grid.certified63488.dphi)
private def q252xRead21 : Source := (q252xRead20.block 13 0x746064608460746043606460436054604360346023d0146003d)
private theorem q252xRead21Ok : q252xRead21.Valid 13 Sample.dphi := (q252xRead20Ok.block (m:=13) (code:=0x746064608460746043606460436054604360346023d0146003d) (by decide +kernel))
private def q252xRead22 : Source := (q252xRead20.block 13 0x747064708470747043706470437054704370347023e0147003e)
private theorem q252xRead22Ok : q252xRead22.Valid 13 Sample.dphi := (q252xRead20Ok.block (m:=13) (code:=0x747064708470747043706470437054704370347023e0147003e) (by decide +kernel))
private def q252xRead23 : Source := ((Grid.aux40960.sinc.append 256 Grid.aux47616.sinc).append 512 (Grid.aux61440.sinc.append 256 Grid.aux81664.sinc))
private theorem q252xRead23Ok : q252xRead23.Valid 1024 Sample.sinc := ((Grid.certified40960.sinc.append Grid.certified47616.sinc).append (Grid.certified61440.sinc.append Grid.certified81664.sinc))
private def q252xRead24 : Source := (q252xRead23.block 13 0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae)
private theorem q252xRead24Ok : q252xRead24.Valid 13 Sample.sinc := (q252xRead23Ok.block (m:=13) (code:=0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae) (by decide +kernel))
private def q252xRead25 : Source := ((((Grid.aux69376.sinc.append 256 Grid.aux69632.sinc).append 512 (Grid.aux75520.sinc.append 256 Grid.aux75776.sinc)).append 1024 ((Grid.aux81152.sinc.append 256 Grid.aux81920.sinc).append 512 (Grid.aux88064.sinc.append 256 Grid.aux94208.sinc))).append 2048 Grid.aux63488.sinc)
private theorem q252xRead25Ok : q252xRead25.Valid 2304 Sample.sinc := ((((Grid.certified69376.sinc.append Grid.certified69632.sinc).append (Grid.certified75520.sinc.append Grid.certified75776.sinc)).append ((Grid.certified81152.sinc.append Grid.certified81920.sinc).append (Grid.certified88064.sinc.append Grid.certified94208.sinc))).append Grid.certified63488.sinc)
private def q252xRead26 : Source := (q252xRead25.block 13 0x747064708470747043706470437054704370347023e0147003e)
private theorem q252xRead26Ok : q252xRead26.Valid 13 Sample.sinc := (q252xRead25Ok.block (m:=13) (code:=0x747064708470747043706470437054704370347023e0147003e) (by decide +kernel))
private def q252xRead27 : Source := ((Grid.aux40960.th.append 256 Grid.aux47616.th).append 512 (Grid.aux61440.th.append 256 Grid.aux81664.th))
private theorem q252xRead27Ok : q252xRead27.Valid 1024 Sample.th := ((Grid.certified40960.th.append Grid.certified47616.th).append (Grid.certified61440.th.append Grid.certified81664.th))
private def q252xRead28 : Source := (q252xRead27.block 13 0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae)
private theorem q252xRead28Ok : q252xRead28.Valid 13 Sample.th := (q252xRead27Ok.block (m:=13) (code:=0x3ab03ab00ae022d00ae022d00ae022d00ae017300ae017300ae) (by decide +kernel))
private def q252xRead29 : Source := ((((Grid.aux69376.th.append 256 Grid.aux69632.th).append 512 (Grid.aux75520.th.append 256 Grid.aux75776.th)).append 1024 ((Grid.aux81152.th.append 256 Grid.aux81920.th).append 512 (Grid.aux88064.th.append 256 Grid.aux94208.th))).append 2048 Grid.aux63488.th)
private theorem q252xRead29Ok : q252xRead29.Valid 2304 Sample.th := ((((Grid.certified69376.th.append Grid.certified69632.th).append (Grid.certified75520.th.append Grid.certified75776.th)).append ((Grid.certified81152.th.append Grid.certified81920.th).append (Grid.certified88064.th.append Grid.certified94208.th))).append Grid.certified63488.th)
private def q252xRead30 : Source := (q252xRead29.block 13 0x747064708470747043706470437054704370347023e0147003e)
private theorem q252xRead30Ok : q252xRead30.Valid 13 Sample.th := (q252xRead29Ok.block (m:=13) (code:=0x747064708470747043706470437054704370347023e0147003e) (by decide +kernel))
private def q252xRead31 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 (Grid.page95232.discount.append 512 Grid.page64512.discount))
private theorem q252xRead31Ok : q252xRead31.Valid 3072 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append (Grid.verified95232.1.append Grid.verified64512.1))
private def q252xRead32 : Source := (q252xRead31.block 13 0x80006000a000800080006000600040004000200020000000000)
private theorem q252xRead32Ok : q252xRead32.Valid 13 Sample.v := (q252xRead31Ok.block (m:=13) (code:=0x80006000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q252xRead33 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 (Grid.page92160.price.append 512 Grid.page61440.price))
private theorem q252xRead33Ok : q252xRead33.Valid 3072 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append (Grid.verified92160.2.append Grid.verified61440.2))
private def q252xRead34 : Source := (q252xRead33.block 13 0x80006000a000800080006000600040004000200020000000000)
private theorem q252xRead34Ok : q252xRead34.Valid 13 Sample.U := (q252xRead33Ok.block (m:=13) (code:=0x80006000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q252xRead35 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 (Grid.page98304.price.append 512 Grid.page67584.price))
private theorem q252xRead35Ok : q252xRead35.Valid 3072 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append (Grid.verified98304.2.append Grid.verified67584.2))
private def q252xRead36 : Source := (q252xRead35.block 13 0x80106010a010801080106010601040104010201020100010001)
private theorem q252xRead36Ok : q252xRead36.Valid 13 Sample.U := (q252xRead35Ok.block (m:=13) (code:=0x80106010a010801080106010601040104010201020100010001) (by decide +kernel))
private def q252xRead37 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 (Grid.page95232.price.append 512 Grid.page64512.price))
private theorem q252xRead37Ok : q252xRead37.Valid 3072 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append (Grid.verified95232.2.append Grid.verified64512.2))
private def q252xRead38 : Source := (q252xRead37.block 13 0x80006000a000800080006000600040004000200020000000000)
private theorem q252xRead38Ok : q252xRead38.Valid 13 Sample.U := (q252xRead37Ok.block (m:=13) (code:=0x80006000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q252xRead39 : Source := (q252xRead37.block 13 0x80106010a010801080106010601040104010201020100010001)
private theorem q252xRead39Ok : q252xRead39.Valid 13 Sample.U := (q252xRead37Ok.block (m:=13) (code:=0x80106010a010801080106010601040104010201020100010001) (by decide +kernel))
private def q252xRead40 : Source := (((Grid.page1024.discount.slice 356 1).append 1 (Grid.page1536.discount.slice 35 1)).append 2 ((Grid.page1024.discount.slice 356 1).append 1 (Grid.page1536.discount.pull 10 0x46231188c46231188c4623)))
private theorem q252xRead40Ok : q252xRead40.Valid 13 Sample.v :=
  (((Grid.verified1024.1.slice (i:=356) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=35) (m:=1) (by decide +kernel))).append ((Grid.verified1024.1.slice (i:=356) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.pullFull 10 0x46231188c46231188c4623)))
private def q252xRead41 : Source := (Grid.page0.discount.pull 13 0x44acb65b2d96cb65b2d97db65f6d9)
private theorem q252xRead41Ok : q252xRead41.Valid 13 Sample.v :=
  (Grid.verified0.1.pullFull 13 0x44acb65b2d96cb65b2d97db65f6d9)
def q252xInput : Cubes := ⟨⟨⟨packedWord(13,43,288246868826128384,0x78000000000c000000000000000000003c00000000078000000000c00000000018000000000240000000004800000000060000000000c0000000000c00000000018000000000),true⟩,⟨packedWord(13,43,288248518093570048,0x78000000000c000000000000000000003c00000000078000000000c00000000018000000000240000000004800000000060000000000c0000000000c00000000018000000000),true⟩⟩,⟨⟨packedWord(13,35,288230492699944288,0x8b43958100000000022d0e5604000000000),true⟩,⟨packedWord(13,35,288230511391641960,0x45a1cac098b439581316872b0262d0e5604c5a1cac098b439581316872b0262d0e5604c5a1cac098b43958120000000022d0e5604800000000),true⟩⟩,⟨⟨packedWord(13,47,288334546288508928,0x5dbe00000000bb7c0000000000000000000176f800000000000000000005dbe0000000000000000000176f8000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(13,48,288386081601093632,0xea5b00000000ea5b000000002edf000000002edf000000000000000000002edf000000000000000000002edf000000000000000000002edf000000002edf000000002edf000000002edf00000000),true⟩⟩,⟨⟨packedWord(13,40,288230376151711744,0x80000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000),true⟩,⟨packedWord(13,0,288231475663339520,0x0),true⟩⟩⟩
def q252xLeaf : LeafData := ⟨⟨⟨q252xRead2,q252xRead4⟩,⟨⟨packedWord(13,34,288230437623431168,0x9c0000000000000009c000000000000000),true⟩,⟨q252xRead5,q252xRead6⟩⟩,⟨⟨packedWord(13,37,288231456872857600,0x4240000000000000001090000000),true⟩,⟨q252xRead7,q252xRead8⟩⟩,⟨packedWord(13,40,288238229806195839,0xfcbab8f06e0000000000fcbab8f06e),packedWord(13,41,288239315270636782,0x14dcb248f63a6e59247b1d372c923d8e9b96491ec74dcb248f63a6e59247b1d372c923d8e9b96491ec74dcb248f6300000000005372c923d8c00000000014dcb248f63)⟩,⟨q252xRead10,q252xRead12⟩,⟨⟨q252xRead14,⟨q252xRead16,q252xRead17⟩⟩,⟨q252xRead19,⟨q252xRead21,q252xRead22⟩⟩⟩,⟨q252xRead24,q252xRead26⟩,⟨q252xRead28,q252xRead30⟩,⟨⟨packedWord(13,5,288231475663339520,0x400000000),packedWord(13,37,288231475663339520,0x1393327420000000006c28a58a2c0000000000000000000000000000000000000000000000000000000)⟩,⟨packedWord(13,41,288233384554995537,0xd5d65572e26aeb2ab9713575955cb89abacaae5c4b1c8ddf9356aeb2ab97100000000001abacaae5c4d5d65572e26aeb2ab971550cec7ac55abacaae5c55433b1eb15),packedWord(13,43,288235577599135342,0x48978d5e8d580099a4ae272c104cbe2e259de4b8b2d01cde736950965605cae600000000000257000e5946cb3fef2eb406cadca108492cf65bb64d9b14d3ae09f4b3315ab38a)⟩,⟨packedWord(13,32,288230381215263797,0x150a351a91e079212de38104a0f861112de38104a0f861112de38104a0f86111858331914aa94127abe283326bf8fb7d),packedWord(13,33,288230381985148218,0x5601eab40e629c01b5807aad0398a7006d601eab40e629c01b5807aad0ac03d5685601eab42b00f55a15807aad0)⟩,⟨packedWord(13,40,288230376151711744,0xf2a135d1430000000000fe83b1dee0000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(13,40,288233880837522345,0x1bf69b9d8e0000000000a15b9418065b2386f7929149a1f3ea5b2386f7929149a1f3ea5b2386f7929149a1f3ea6822021ae6f9cc2838e94213e4d73fcd8f5c6ac6),true⟩⟩⟩,⟨⟨q252xRead32,none⟩,⟨⟨q252xRead34,q252xRead36⟩,⟨q252xRead38,q252xRead39⟩,q252xRead40,q252xRead41,⟨packedWord(13,17,288231475663339561,0x48c93fc00000000004880244063003180737839bc82804140),packedWord(13,19,288231475663339708,0x50f484740000000000050e00a1c06ef00dde0815e102bc92371246e)⟩,⟨packedWord(13,26,288233595861708542,0x2bf929daf6fcec000000afe4a76bf929daf6fceebdbf3bad87ea6b61fa9a5a0fd69683f58513192144c64),packedWord(13,26,288233595863594211,0x2bf92d4af6fdc4000000afe4b52bf92d4af6fdc6bdbf71ad87f7ab61fdea5a10a29684288513236144c8d)⟩,⟨packedWord(13,24,288233595896593405,0xabb681ab466c000000abb681abb681ab466cab466ca972f9a972f9a1d35ea1d35e823799823799),packedWord(13,24,288233595898479115,0xabb68eab4679000000abb68eabb68eab4679ab4679a97306a97306a1d36ba1d36b8237a38237a3)⟩⟩,⟨⟨packedWord(13,32,288230381215263797,0x150a351a91e079212de38104a0f861112de38104a0f861112de38104a0f86111858331914aa94127abe283326bf8fb7d),packedWord(13,33,288230381985148218,0x5601eab40e629c01b5807aad0398a7006d601eab40e629c01b5807aad0ac03d5685601eab42b00f55a15807aad0),packedWord(13,32,288230381573009410,0xbae397edc709b8249ef940ee76b86cf49ef940ee76b86cf49ef940ee76b86cfd339d3baa4721e5cef2ed826bf89dc9d),packedWord(13,32,288230381573009411,0xbae397edc709b8249ef940ee76b86cf49ef940ee76b86cf49ef940ee76b86cfd339d3baa4721e5cef2ed826bf89dc9d)⟩,⟨packedWord(13,35,288230421932097083,0x16b8dbdcf35c2eaa98000000001a22221db16b8dbdce68888876cc2c016551a22221db4ea4ee05ca0149d8d9c65b1b56b99d208f6),packedWord(13,36,288230428560959664,0xafaf6010d3c9596dd6afaf6010d3c9596dd6afaf6010d3c9596dd6afaf6010d80787bafbafaf6010d80787bafbafaf6010d),packedWord(13,35,288230425022768401,0xc8e8b5a5ccbe8af6451dc31215196d635f14770c485465b58d7d396d9eb25196d635f722c415610f65a383626a7a26950d822d60),packedWord(13,35,288230425022768402,0xc8e8b5a5ccbe8af6451dc31215196d635f14770c485465b58d7d396d9eb25196d635f722c415610f65a383626a7a26950d822d60)⟩,⟨packedWord(13,21,288231475661321459,0x1ec6abf5bc0800003d8d57ec6abf5bc0fade07ce6efe7377ea148f50a46fd82f7ec17),packedWord(13,19,288231475662889233,0x6ddfadb528000036efd6ddfadb529b6a5365b56cb6ad0ec1a1d82ab3d5567a),packedWord(13,20,288231475662386258,0xe89a4e827800000e89a4e89a4e8278e8278e6256e6256dd24add24ab4cd2b4cd2),packedWord(13,20,288231475662386259,0xe89a4e827800000e89a4e89a4e8278e8278e6256e6256dd24add24ab4cd2b4cd2)⟩,⟨packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0)⟩,⟨packedWord(13,26,288231475614105119,0x2eea343bb2b248000000bbae0caeeda6fbb36f56ed7487b9209cae72ea8b23286ec2c6ae9434dd6381dce),packedWord(13,23,288231475656229355,0x6c5fe7d7ea48000003633b46c6eead82e65b0e503558a5eb49cece2ee59c5dcaa247fd448ff),packedWord(13,25,288231475644184862,0x123e87c918d33000000247ed69240b9391a4c148e45de3fab312118918abcb1450373dca780adf6603),packedWord(13,25,288231475644184863,0x123e87c918d33000000247ed69240b9391a4c148e45de3fab312118918abcb1450373dca780adf6603)⟩⟩,⟨packedWord(13,26,288233595861708542,0x2bf929daf6fcec000000afe4a76bf929daf6fceebdbf3bad87ea6b61fa9a5a0fd69683f58513192144c64),packedWord(13,24,288233595898479115,0xabb68eab4679000000abb68eabb68eab4679ab4679a97306a97306a1d36ba1d36b8237a38237a3),packedWord(13,25,288233595885978172,0x15bee94ad84e58000002b7dd295bee94ad84e5d6c272eae9b4f574da7a3e228d1f11460f1c15078e0a),packedWord(13,25,288233595885978173,0x15bee94ad84e58000002b7dd295bee94ad84e5d6c272eae9b4f574da7a3e228d1f11460f1c15078e0a)⟩,⟨packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0)⟩,⟨⟨packedWord(13,40,288238229806195839,0xfcbab8f06e0000000000fcbab8f06e),packedWord(13,41,288239315270636782,0x14dcb248f63a6e59247b1d372c923d8e9b96491ec74dcb248f63a6e59247b1d372c923d8e9b96491ec74dcb248f6300000000005372c923d8c00000000014dcb248f63),packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0)⟩,⟨packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0)⟩,packedWord(13,0,288230376151711744,0x0),packedWord(13,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q252xLeafValid : q252xLeaf.Valid 13 := ⟨⟨⟨q252xRead2Ok,q252xRead4Ok⟩,⟨q252xRead5Ok,q252xRead6Ok⟩,⟨q252xRead7Ok,q252xRead8Ok⟩,⟨q252xRead10Ok,q252xRead12Ok⟩,⟨⟨q252xRead14Ok,⟨q252xRead16Ok,q252xRead17Ok⟩⟩,⟨q252xRead19Ok,⟨q252xRead21Ok,q252xRead22Ok⟩⟩⟩,⟨q252xRead24Ok,q252xRead26Ok⟩,⟨q252xRead28Ok,q252xRead30Ok⟩⟩,⟨⟨q252xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q252xRead34Ok,q252xRead36Ok⟩,⟨q252xRead38Ok,q252xRead39Ok⟩,q252xRead40Ok,q252xRead41Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q252xCheck : Wide.crossing q252xLeaf 13 pMidNine .long q252xInput = true := by decide +kernel
theorem q252xDone  : Solved pMidNine .long 1 13 q252xInput := Wide.crossing_correct q252xLeafValid q252xCheck
end FreeOrder.FullInfo.Packed.GenRawNineLong
