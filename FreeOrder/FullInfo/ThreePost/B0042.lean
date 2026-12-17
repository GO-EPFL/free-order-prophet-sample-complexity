import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page37
import FreeOrder.FullInfo.AuxGrid.Page45
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile61440
import FreeOrder.FullInfo.HighGrid.Tile66048
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.HighGrid.Tile72192
import FreeOrder.FullInfo.HighGrid.Tile78336
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile90624
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page16
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page19
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page29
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
namespace FreeOrder.FullInfo.Packed.GenThreePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q42xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q42xRead1Ok : q42xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q42xRead2 : Source := (q42xRead1.block 15 0x80006000400020000000800060004000200000008000600040002000000)
private theorem q42xRead2Ok : q42xRead2.Valid 15 Sample.v := (q42xRead1Ok.block (m:=15) (code:=0x80006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q42xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q42xRead3Ok : q42xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q42xRead4 : Source := (q42xRead3.block 15 0x80006000400020000000800060004000200000008000600040002000000)
private theorem q42xRead4Ok : q42xRead4.Valid 15 Sample.v := (q42xRead3Ok.block (m:=15) (code:=0x80006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q42xRead5 : Source := (Grid.page0.discount.pull 15 0xa45229148a45229148a46633198cc6629)
private theorem q42xRead5Ok : q42xRead5.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0xa45229148a45229148a46633198cc6629)
private def q42xRead6 : Source := (Grid.page0.discount.pull 15 0xa8542a150a8542a150a868341a0d0682a)
private theorem q42xRead6Ok : q42xRead6.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0xa8542a150a8542a150a868341a0d0682a)
private def q42xRead7 : Source := (Grid.page7168.discount.pull 15 0x341a0d068341a0d068341a0d068341b82)
private theorem q42xRead7Ok : q42xRead7.Valid 15 Sample.v :=
  (Grid.verified7168.1.pullFull 15 0x341a0d068341a0d068341a0d068341b82)
private def q42xRead8 : Source := (Grid.page7168.discount.pull 15 0x381c0e070381c0e070381c0e070381d83)
private theorem q42xRead8Ok : q42xRead8.Valid 15 Sample.v :=
  (Grid.verified7168.1.pullFull 15 0x381c0e070381c0e070381c0e070381d83)
private def q42xRead9 : Source := (((Grid.page1024.discount.append 512 Grid.page4096.discount).append 1024 (Grid.page10240.discount.append 512 Grid.page16384.discount)).append 2048 Grid.page22528.discount)
private theorem q42xRead9Ok : q42xRead9.Valid 2560 Sample.v := (((Grid.verified1024.1.append Grid.verified4096.1).append (Grid.verified10240.1.append Grid.verified16384.1)).append Grid.verified22528.1)
private def q42xRead10 : Source := (q42xRead9.block 15 0xd000d000d000d000d000d000d000d000d000d098a078a058a038a0182)
private theorem q42xRead10Ok : q42xRead10.Valid 15 Sample.v := (q42xRead9Ok.block (m:=15) (code:=0xd000d000d000d000d000d000d000d000d000d098a078a058a038a0182) (by decide +kernel))
private def q42xRead11 : Source := ((((Grid.page27136.discount.append 512 Grid.page40960.discount).append 1024 (Grid.page47104.discount.append 512 Grid.page53248.discount)).append 2048 ((Grid.page59392.discount.append 512 Grid.page34816.discount).append 1024 (Grid.page33280.discount.append 512 Grid.page39424.discount))).append 4096 (((Grid.page45568.discount.append 512 Grid.page51712.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page17920.discount)).append 2048 ((Grid.page24064.discount.append 512 Grid.page30208.discount).append 1024 Grid.page36352.discount)))
private theorem q42xRead11Ok : q42xRead11.Valid 7680 Sample.v := ((((Grid.verified27136.1.append Grid.verified40960.1).append (Grid.verified47104.1.append Grid.verified53248.1)).append ((Grid.verified59392.1.append Grid.verified34816.1).append (Grid.verified33280.1.append Grid.verified39424.1))).append (((Grid.verified45568.1.append Grid.verified51712.1).append (Grid.verified11776.1.append Grid.verified17920.1)).append ((Grid.verified24064.1.append Grid.verified30208.1).append Grid.verified36352.1)))
private def q42xRead12 : Source := (q42xRead11.block 15 0x1db31bb319b317b315b313b111b10fb10db10b9c099c079c059c039c01b1)
private theorem q42xRead12Ok : q42xRead12.Valid 15 Sample.v := (q42xRead11Ok.block (m:=15) (code:=0x1db31bb319b317b315b313b111b10fb10db10b9c099c079c059c039c01b1) (by decide +kernel))
private def q42xRead13 : Source := (((Grid.aux46080.phi.slice 78 1).append 1 (Grid.aux38400.phi.pull 5 0x633198cc663)).append 6 ((Grid.aux46080.phi.pull 4 0x271389c4e).append 4 (Grid.aux61440.phi.pull 5 0x4c26130984c)))
private theorem q42xRead13Ok : q42xRead13.Valid 15 Sample.phi :=
  (((Grid.certified46080.phi.slice (i:=78) (m:=1) (by decide +kernel)).append (Grid.certified38400.phi.short 5 0x633198cc663 (by decide +kernel))).append ((Grid.certified46080.phi.short 4 0x271389c4e (by decide +kernel)).append (Grid.certified61440.phi.short 5 0x4c26130984c (by decide +kernel))))
private def q42xRead14 : Source := (((Grid.aux46080.dphi.slice 78 1).append 1 (Grid.aux38400.dphi.pull 5 0x633198cc663)).append 6 ((Grid.aux46080.dphi.pull 4 0x271389c4e).append 4 (Grid.aux61440.dphi.pull 5 0x4c26130984c)))
private theorem q42xRead14Ok : q42xRead14.Valid 15 Sample.dphi :=
  (((Grid.certified46080.dphi.slice (i:=78) (m:=1) (by decide +kernel)).append (Grid.certified38400.dphi.short 5 0x633198cc663 (by decide +kernel))).append ((Grid.certified46080.dphi.short 4 0x271389c4e (by decide +kernel)).append (Grid.certified61440.dphi.short 5 0x4c26130984c (by decide +kernel))))
private def q42xRead15 : Source := (((Grid.aux46080.dphi.slice 79 1).append 1 (Grid.aux38400.dphi.pull 5 0x6432190c864)).append 6 ((Grid.aux46080.dphi.pull 4 0x2793c9e4f).append 4 (Grid.aux61440.dphi.pull 5 0x4d269349a4d)))
private theorem q42xRead15Ok : q42xRead15.Valid 15 Sample.dphi :=
  (((Grid.certified46080.dphi.slice (i:=79) (m:=1) (by decide +kernel)).append (Grid.certified38400.dphi.short 5 0x6432190c864 (by decide +kernel))).append ((Grid.certified46080.dphi.short 4 0x2793c9e4f (by decide +kernel)).append (Grid.certified61440.dphi.short 5 0x4d269349a4d (by decide +kernel))))
private def q42xRead16 : Source := (((Grid.aux66048.phi.append 256 Grid.aux69120.phi).append 512 (Grid.aux66304.phi.append 256 Grid.aux72448.phi)).append 1024 ((Grid.aux78592.phi.append 256 Grid.aux84736.phi).append 512 Grid.aux90880.phi))
private theorem q42xRead16Ok : q42xRead16.Valid 1792 Sample.phi := (((Grid.certified66048.phi.append Grid.certified69120.phi).append (Grid.certified66304.phi.append Grid.certified72448.phi)).append ((Grid.certified78592.phi.append Grid.certified84736.phi).append Grid.certified90880.phi))
private def q42xRead17 : Source := (q42xRead16.block 15 0x6f305f304f303f302f306f305f304f303f302f30175017501750175007e)
private theorem q42xRead17Ok : q42xRead17.Valid 15 Sample.phi := (q42xRead16Ok.block (m:=15) (code:=0x6f305f304f303f302f306f305f304f303f302f30175017501750175007e) (by decide +kernel))
private def q42xRead18 : Source := (((Grid.aux66048.dphi.append 256 Grid.aux69120.dphi).append 512 (Grid.aux66304.dphi.append 256 Grid.aux72448.dphi)).append 1024 ((Grid.aux78592.dphi.append 256 Grid.aux84736.dphi).append 512 Grid.aux90880.dphi))
private theorem q42xRead18Ok : q42xRead18.Valid 1792 Sample.dphi := (((Grid.certified66048.dphi.append Grid.certified69120.dphi).append (Grid.certified66304.dphi.append Grid.certified72448.dphi)).append ((Grid.certified78592.dphi.append Grid.certified84736.dphi).append Grid.certified90880.dphi))
private def q42xRead19 : Source := (q42xRead18.block 15 0x6f305f304f303f302f306f305f304f303f302f30175017501750175007e)
private theorem q42xRead19Ok : q42xRead19.Valid 15 Sample.dphi := (q42xRead18Ok.block (m:=15) (code:=0x6f305f304f303f302f306f305f304f303f302f30175017501750175007e) (by decide +kernel))
private def q42xRead20 : Source := (q42xRead18.block 15 0x6f405f404f403f402f406f405f404f403f402f40176017601760176007f)
private theorem q42xRead20Ok : q42xRead20.Valid 15 Sample.dphi := (q42xRead18Ok.block (m:=15) (code:=0x6f405f404f403f402f406f405f404f403f402f40176017601760176007f) (by decide +kernel))
private def q42xRead21 : Source := (((Grid.aux46080.sinc.slice 78 1).append 1 (Grid.aux38400.sinc.pull 5 0x633198cc663)).append 6 ((Grid.aux46080.sinc.pull 4 0x271389c4e).append 4 (Grid.aux61440.sinc.pull 5 0x4c26130984c)))
private theorem q42xRead21Ok : q42xRead21.Valid 15 Sample.sinc :=
  (((Grid.certified46080.sinc.slice (i:=78) (m:=1) (by decide +kernel)).append (Grid.certified38400.sinc.short 5 0x633198cc663 (by decide +kernel))).append ((Grid.certified46080.sinc.short 4 0x271389c4e (by decide +kernel)).append (Grid.certified61440.sinc.short 5 0x4c26130984c (by decide +kernel))))
private def q42xRead22 : Source := (((Grid.aux66048.sinc.append 256 Grid.aux69120.sinc).append 512 (Grid.aux66304.sinc.append 256 Grid.aux72448.sinc)).append 1024 ((Grid.aux78592.sinc.append 256 Grid.aux84736.sinc).append 512 Grid.aux90880.sinc))
private theorem q42xRead22Ok : q42xRead22.Valid 1792 Sample.sinc := (((Grid.certified66048.sinc.append Grid.certified69120.sinc).append (Grid.certified66304.sinc.append Grid.certified72448.sinc)).append ((Grid.certified78592.sinc.append Grid.certified84736.sinc).append Grid.certified90880.sinc))
private def q42xRead23 : Source := (q42xRead22.block 15 0x6f405f404f403f402f406f405f404f403f402f40176017601760176007f)
private theorem q42xRead23Ok : q42xRead23.Valid 15 Sample.sinc := (q42xRead22Ok.block (m:=15) (code:=0x6f405f404f403f402f406f405f404f403f402f40176017601760176007f) (by decide +kernel))
private def q42xRead24 : Source := (((Grid.aux46080.th.slice 78 1).append 1 (Grid.aux38400.th.pull 5 0x633198cc663)).append 6 ((Grid.aux46080.th.pull 4 0x271389c4e).append 4 (Grid.aux61440.th.pull 5 0x4c26130984c)))
private theorem q42xRead24Ok : q42xRead24.Valid 15 Sample.th :=
  (((Grid.certified46080.th.slice (i:=78) (m:=1) (by decide +kernel)).append (Grid.certified38400.th.short 5 0x633198cc663 (by decide +kernel))).append ((Grid.certified46080.th.short 4 0x271389c4e (by decide +kernel)).append (Grid.certified61440.th.short 5 0x4c26130984c (by decide +kernel))))
private def q42xRead25 : Source := (((Grid.aux66048.th.append 256 Grid.aux69120.th).append 512 (Grid.aux66304.th.append 256 Grid.aux72448.th)).append 1024 ((Grid.aux78592.th.append 256 Grid.aux84736.th).append 512 Grid.aux90880.th))
private theorem q42xRead25Ok : q42xRead25.Valid 1792 Sample.th := (((Grid.certified66048.th.append Grid.certified69120.th).append (Grid.certified66304.th.append Grid.certified72448.th)).append ((Grid.certified78592.th.append Grid.certified84736.th).append Grid.certified90880.th))
private def q42xRead26 : Source := (q42xRead25.block 15 0x6f405f404f403f402f406f405f404f403f402f40176017601760176007f)
private theorem q42xRead26Ok : q42xRead26.Valid 15 Sample.th := (q42xRead25Ok.block (m:=15) (code:=0x6f405f404f403f402f406f405f404f403f402f40176017601760176007f) (by decide +kernel))
private def q42xRead27 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q42xRead27Ok : q42xRead27.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q42xRead28 : Source := (q42xRead27.block 15 0x80006000400020000000800060004000200000008000600040002000000)
private theorem q42xRead28Ok : q42xRead28.Valid 15 Sample.v := (q42xRead27Ok.block (m:=15) (code:=0x80006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q42xRead29 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q42xRead29Ok : q42xRead29.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q42xRead30 : Source := (q42xRead29.block 15 0x80006000400020000000800060004000200000008000600040002000000)
private theorem q42xRead30Ok : q42xRead30.Valid 15 Sample.U := (q42xRead29Ok.block (m:=15) (code:=0x80006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q42xRead31 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q42xRead31Ok : q42xRead31.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q42xRead32 : Source := (q42xRead31.block 15 0x80106010401020100010801060104010201000108010601040102010001)
private theorem q42xRead32Ok : q42xRead32.Valid 15 Sample.U := (q42xRead31Ok.block (m:=15) (code:=0x80106010401020100010801060104010201000108010601040102010001) (by decide +kernel))
private def q42xRead33 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q42xRead33Ok : q42xRead33.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q42xRead34 : Source := (q42xRead33.block 15 0x80006000400020000000800060004000200000008000600040002000000)
private theorem q42xRead34Ok : q42xRead34.Valid 15 Sample.U := (q42xRead33Ok.block (m:=15) (code:=0x80006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q42xRead35 : Source := (q42xRead33.block 15 0x80106010401020100010801060104010201000108010601040102010001)
private theorem q42xRead35Ok : q42xRead35.Valid 15 Sample.U := (q42xRead33Ok.block (m:=15) (code:=0x80106010401020100010801060104010201000108010601040102010001) (by decide +kernel))
private def q42xRead36 : Source := (((Grid.page2048.discount.slice 380 1).append 1 (Grid.page2560.discount.pull 13 0x19794ad87f62b158ac5986532994ca)).append 14 (Grid.page3072.discount.slice 1 1))
private theorem q42xRead36Ok : q42xRead36.Valid 15 Sample.v :=
  (((Grid.verified2048.1.slice (i:=380) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.pullFull 13 0x19794ad87f62b158ac5986532994ca)).append (Grid.verified3072.1.slice (i:=1) (m:=1) (by decide +kernel)))
private def q42xRead37 : Source := (Grid.page0.discount.pull 15 0x164b2592cbe8b2592c964de6f379bcde59)
private theorem q42xRead37Ok : q42xRead37.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0x164b2592cbe8b2592c964de6f379bcde59)
def q42xInput : Cubes := ⟨⟨⟨packedWord(15,43,288248518093570048,0x1800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(15,43,288250167361011712,0x1800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(15,33,288230398141944299,0x28f5c28f747ae147ba3d70a3dd1eb851ee8f5c28f600000000),true⟩,⟨packedWord(15,33,288230403639502438,0x51eb851f28f5c28f947ae147ca3d70a3e51eb851f28f5c28f947ae147ca3d70a3e51eb851f28f5c28f947ae147ca3d70a3e51eb851f28f5c28f800000000),true⟩⟩,⟨⟨packedWord(15,49,288643758164017152,0x5dbe000000002edf00000000176f800000000bb7c000000005dbe00000000176f800000000bb7c000000005dbe000000002edf0000000000000000000000000000000000000000000000000000000000000000000000bb7c00000000),true⟩,⟨packedWord(15,50,288849899414355968,0x3a96c00000000ea5b000000003a96c00000000ea5b000000003a96c000000002edf000000000bb7c000000002edf000000000bb7c000000002edf00000000000000000000000000000000000000000000000000000000000bb7c00000000),true⟩⟩,⟨⟨packedWord(15,0,288231475663339520,0x0),true⟩,⟨packedWord(15,0,288256764430778368,0x0),true⟩⟩⟩
def q42xLeaf : LeafData := ⟨⟨⟨q42xRead2,q42xRead4⟩,⟨⟨packedWord(15,32,288230387157565440,0xa0000000a0000000a0000000a0000000a000000000000000),true⟩,⟨q42xRead5,q42xRead6⟩⟩,⟨⟨packedWord(15,37,288232303786721280,0x1750000000),true⟩,⟨q42xRead7,q42xRead8⟩⟩,⟨packedWord(15,43,288267026539303477,0x6aaaaaab04b),packedWord(15,44,288274356616823425,0xa0000000294a0000000294a0000000294a0000000294a0000000294a0000000294a0000000294a0000000294a00000002940000000000000000000000000000000000000000000000000000000a0000000294)⟩,⟨q42xRead10,q42xRead12⟩,⟨⟨q42xRead13,⟨q42xRead14,q42xRead15⟩⟩,⟨q42xRead17,⟨q42xRead19,q42xRead20⟩⟩⟩,⟨q42xRead21,q42xRead23⟩,⟨q42xRead24,q42xRead26⟩,⟨⟨packedWord(15,32,288231475663339520,0x43e90005540b006b05be0865dd7ca917100600000009000000c100000f290001308c0000915900000000000000040000005c0000073c0017e50d),packedWord(15,41,288231475678483122,0x6115630ff2308ab187f9184558c3fc8c22ac61fe46115630ff2308ab187f9184558c3fc8c22ac61fe46115630ff2308ab187f90000000000000089dafb8005b5180414404fbe566f02679aa506)⟩,⟨packedWord(15,44,288247514311622837,0x32d9d8fa8b032d9d8fa8b032d9d8fa8b032d9d8fa8b032d9d8fa8b032d9d8fa8b032d9d8fa8b032d9d8fa8b032d9d8fa8b032d9d8fa8b011f7e2ca37b0e8d8f0240d000000000009662df7c2f37d25c598b32),packedWord(15,45,288252474735528356,0x7794a714e90bbbf204e5533dc686817604eabc0fc216cedf32558d93fbcd78230ed5de69a51d667ef30189e0f5778d75b46d0e7c9c735bd1c00728acfef8003683815930000000000027ccb4533ca1dd783d877a8)⟩,⟨packedWord(15,30,288230377140177801,0x1109f51492ef3fd3bc1f6d55c21eb4716b98bdc5ae62f716b98bdc5ae62fa7b56513964e9d6e593a75b964e9d6e593a759c5ae62f),packedWord(15,31,288230377615897017,0xe8501d39d0a03a73a14074e74280e9eb85228b570a4516ae148a2d5c29145ab85228b1d0a03a7)⟩,⟨packedWord(15,40,288230376151711744,0xfcc80f84a9fcd0914d06fd7c25ea9500000000000000000000),true⟩,⟨packedWord(15,41,288238462545658220,0x50192d777b9e9a57170eca677c96db22a7f5f7584000000000019df6f2a16ccefb7950b6677dbca85b33bede542d9eb7a63356a632b41f4f53195a0fa7a98cad07d3d4c65683e9eacefb7950b6),true⟩⟩⟩,⟨⟨q42xRead28,none⟩,⟨⟨q42xRead30,q42xRead32⟩,⟨q42xRead34,q42xRead35⟩,q42xRead36,q42xRead37,⟨packedWord(15,15,288231475663339561,0x4883181cdf05000000091063039be0a0000001220c60737c140),packedWord(15,17,288231475663339708,0x50e0dde2057c91b80000028706ef102be48dc0000014383778815f246e)⟩,⟨packedWord(15,24,288233595896593250,0xab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000),packedWord(15,24,288233595898478960,0xab4647a972e4a1d35182379b000000ab4647a972e4a1d35182379b000000ab4647a972e4a1d35182379b000000)⟩,⟨packedWord(15,22,288233595905127318,0x297ee8a43b4e73b607e6f1400000a5fba290ed39ced81f9bc500000297ee8a43b4e73b607e6f1400000),packedWord(15,22,288233595907013038,0x297eeba43b5a73b637e6f2000000a5fbae90ed69ced8df9bc800000297eeba43b5a73b637e6f2000000)⟩⟩,⟨⟨packedWord(15,30,288230377140177801,0x1109f51492ef3fd3bc1f6d55c21eb4716b98bdc5ae62f716b98bdc5ae62fa7b56513964e9d6e593a75b964e9d6e593a759c5ae62f),packedWord(15,31,288230377615897017,0xe8501d39d0a03a73a14074e74280e9eb85228b570a4516ae148a2d5c29145ab85228b1d0a03a7),packedWord(15,31,288230377331901871,0x179a1a30628a65f13527c5035ff7684eb01e389d603c713ac078e27580f1c5cb672b3c52de6518a5bcca314b79946296f3289d603c71),packedWord(15,31,288230377331901872,0x179a1a30628a65f13527c5035ff7684eb01e389d603c713ac078e27580f1c5cb672b3c52de6518a5bcca314b79946296f3289d603c71)⟩,⟨packedWord(15,34,288230423448990935,0x309ce7e05a1b72941a92d488c3d4c00174000000000c2739f81686dca506a4b52230f530005d3495b4b16d256d2c5b495b4b16d256d2c5be8eb91e9),packedWord(15,36,288230444790752107,0x4e25c1c084e25c1c084e25c1c084e25c1c088a2ce667e8a2ce667e8a2ce667e8a2ce667e8a2ce667e4e25c1c08),packedWord(15,35,288230432155557095,0x424ad44e11423135e360275d9696851d9c8d2f1eded9a5e3dbdb34bc7b7b66978f6f6df441b14555af45196ab5e8a32d56bd1465aad7a28cb32d33be5f),packedWord(15,35,288230432155557096,0x424ad44e11423135e360275d9696851d9c8d2f1eded9a5e3dbdb34bc7b7b66978f6f6df441b14555af45196ab5e8a32d56bd1465aad7a28cb32d33be5f)⟩,⟨packedWord(15,19,288231475662889226,0x1b6a5365b568760aacf4000036d4a6cb6ad0ec1559e800006da94d96d5a1d82ab3d00000),packedWord(15,17,288231475663239051,0x61e03083574f09873000030f01841aba784c39800018780c20d5d3c261cc0000),packedWord(15,18,288231475663126820,0x33cd2cd69b1584a15e00000cf34b35a6c56128578000033cd2cd69b1584a15e00000),packedWord(15,18,288231475663126821,0x33cd2cd69b1584a15e00000cf34b35a6c56128578000033cd2cd69b1584a15e00000)⟩,⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,⟨packedWord(15,26,288231475602377497,0x39f085fe5405c36b5504afde454000000e80417798a67dddd8c02e253962e821dfa09951e6c251f8213d2c48edd0464f3a),packedWord(15,24,288231475650765216,0xbf661dbdbcc7b652e7950f6a000000bf8424be44ffb8b4f59fbf815fce59bfa22bbecd37bb1704aa6f972fe723),packedWord(15,25,288231475635631102,0x693e67342debd8fbd3da1f70400000034b193fa2db1dca8dc3d5de73122b353a5e01cd1fd776689da2dc3572434fca),packedWord(15,25,288231475635631103,0x693e67342debd8fbd3da1f70400000034b193fa2db1dca8dc3d5de73122b353a5e01cd1fd776689da2dc3572434fca)⟩⟩,⟨packedWord(15,24,288233595896593250,0xab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000),packedWord(15,22,288233595907013038,0x297eeba43b5a73b637e6f2000000a5fbae90ed69ced8df9bc800000297eeba43b5a73b637e6f2000000),packedWord(15,23,288233595903250502,0x151822a9bde0cfbf9d806c8e000002a3045537bc19f7f3b00d91c0000054608aa6f7833efe7601b23800000),packedWord(15,23,288233595903250503,0x151822a9bde0cfbf9d806c8e000002a3045537bc19f7f3b00d91c0000054608aa6f7833efe7601b23800000)⟩,⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,⟨⟨packedWord(15,43,288267026539303477,0x6aaaaaab04b),packedWord(15,44,288274356616823425,0xa0000000294a0000000294a0000000294a0000000294a0000000294a0000000294a0000000294a0000000294a00000002940000000000000000000000000000000000000000000000000000000a0000000294),packedWord(15,44,288270358392721568,0x3a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e00000000000000000000000000000000000000000000000000000000814afd6a88f),packedWord(15,44,288270358392721569,0x3a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e03a2e8ba31e00000000000000000000000000000000000000000000000000000000814afd6a88f)⟩,⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q42xLeafValid : q42xLeaf.Valid 15 := ⟨⟨⟨q42xRead2Ok,q42xRead4Ok⟩,⟨q42xRead5Ok,q42xRead6Ok⟩,⟨q42xRead7Ok,q42xRead8Ok⟩,⟨q42xRead10Ok,q42xRead12Ok⟩,⟨⟨q42xRead13Ok,⟨q42xRead14Ok,q42xRead15Ok⟩⟩,⟨q42xRead17Ok,⟨q42xRead19Ok,q42xRead20Ok⟩⟩⟩,⟨q42xRead21Ok,q42xRead23Ok⟩,⟨q42xRead24Ok,q42xRead26Ok⟩⟩,⟨⟨q42xRead28Ok,(by intro t ht; cases ht)⟩,⟨⟨q42xRead30Ok,q42xRead32Ok⟩,⟨q42xRead34Ok,q42xRead35Ok⟩,q42xRead36Ok,q42xRead37Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q42xCheck : Wide.direct q42xLeaf 15 pMiddleThree .post q42xInput = true := by decide +kernel
theorem q42xDone  : Solved pMiddleThree .post 1 15 q42xInput := Wide.direct_correct q42xLeafValid q42xCheck
end FreeOrder.FullInfo.Packed.GenThreePost
