import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page27
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.AuxGrid.Page40
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile70656
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile76800
import FreeOrder.FullInfo.HighGrid.Tile82944
import FreeOrder.FullInfo.HighGrid.Tile89088
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page28
import FreeOrder.FullInfo.PriceGrid.Page29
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
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q188xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q188xRead1Ok : q188xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q188xRead2 : Source := (q188xRead1.block 22 0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000)
private theorem q188xRead2Ok : q188xRead2.Valid 22 Sample.v := (q188xRead1Ok.block (m:=22) (code:=0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000) (by decide +kernel))
private def q188xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q188xRead3Ok : q188xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q188xRead4 : Source := (q188xRead3.block 22 0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000)
private theorem q188xRead4Ok : q188xRead4.Valid 22 Sample.v := (q188xRead3Ok.block (m:=22) (code:=0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000) (by decide +kernel))
private def q188xRead5 : Source := (Grid.page0.discount.pull 22 0x180c06030180c06030180c090301812060302412090482412)
private theorem q188xRead5Ok : q188xRead5.Valid 22 Sample.v :=
  (Grid.verified0.1.pullFull 22 0x180c06030180c06030180c090301812060302412090482412)
private def q188xRead6 : Source := (Grid.page0.discount.pull 22 0x1a0d068341a0d068341a0d098341a130683426130984c2613)
private theorem q188xRead6Ok : q188xRead6.Valid 22 Sample.v :=
  (Grid.verified0.1.pullFull 22 0x1a0d068341a0d068341a0d098341a130683426130984c2613)
private def q188xRead7 : Source := (Grid.page8704.discount.pull 22 0x2c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361)
private theorem q188xRead7Ok : q188xRead7.Valid 22 Sample.v :=
  (Grid.verified8704.1.pullFull 22 0x2c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361)
private def q188xRead8 : Source := (Grid.page8704.discount.pull 22 0x2c562b158ac562b158ac562b158ac562b158ac562b158ac562)
private theorem q188xRead8Ok : q188xRead8.Valid 22 Sample.v :=
  (Grid.verified8704.1.pullFull 22 0x2c562b158ac562b158ac562b158ac562b158ac562b158ac562)
private def q188xRead9 : Source := ((Grid.page2560.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page17920.discount))
private theorem q188xRead9Ok : q188xRead9.Valid 2048 Sample.v := ((Grid.verified2560.1.append Grid.verified5632.1).append (Grid.verified11776.1.append Grid.verified17920.1))
private def q188xRead10 : Source := (q188xRead9.block 22 0x16101610161016101610161016101610161016107d40161016105d40161016103d40161016103d401610161)
private theorem q188xRead10Ok : q188xRead10.Valid 22 Sample.v := (q188xRead9Ok.block (m:=22) (code:=0x16101610161016101610161016101610161016107d40161016105d40161016103d40161016103d401610161) (by decide +kernel))
private def q188xRead11 : Source := ((((Grid.page31744.discount.append 512 Grid.page37888.discount).append 1024 (Grid.page44032.discount.append 512 Grid.page45568.discount)).append 2048 ((Grid.page51712.discount.append 512 Grid.page57856.discount).append 1024 (Grid.page48640.discount.append 512 Grid.page64000.discount))).append 4096 (((Grid.page54784.discount.append 512 Grid.page70144.discount).append 1024 (Grid.page60928.discount.append 512 Grid.page36352.discount)).append 2048 (Grid.page42496.discount.append 512 Grid.page24064.discount)))
private theorem q188xRead11Ok : q188xRead11.Valid 7168 Sample.v := ((((Grid.verified31744.1.append Grid.verified37888.1).append (Grid.verified44032.1.append Grid.verified45568.1)).append ((Grid.verified51712.1.append Grid.verified57856.1).append (Grid.verified48640.1.append Grid.verified64000.1))).append (((Grid.verified54784.1.append Grid.verified70144.1).append (Grid.verified60928.1.append Grid.verified36352.1)).append (Grid.verified42496.1.append Grid.verified24064.1)))
private def q188xRead12 : Source := (q188xRead11.block 22 0x1bed15ea11ea0dea19ea19ea17ea17ea15ea15ea13dd11ea11ea0fdd0dea0dea0bdd09dd07dd05de03de01de)
private theorem q188xRead12Ok : q188xRead12.Valid 22 Sample.v := (q188xRead11Ok.block (m:=22) (code:=0x1bed15ea11ea0dea19ea19ea17ea17ea15ea15ea13dd11ea11ea0fdd0dea0dea0bdd09dd07dd05de03de01de) (by decide +kernel))
private def q188xRead13 : Source := ((Grid.aux41472.phi.append 256 Grid.aux27648.phi).append 512 (Grid.aux36864.phi.append 256 Grid.aux73728.phi))
private theorem q188xRead13Ok : q188xRead13.Valid 1024 Sample.phi := ((Grid.certified41472.phi.append Grid.certified27648.phi).append (Grid.certified36864.phi.append Grid.certified73728.phi))
private def q188xRead14 : Source := (q188xRead13.block 22 0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021)
private theorem q188xRead14Ok : q188xRead14.Valid 22 Sample.phi := (q188xRead13Ok.block (m:=22) (code:=0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021) (by decide +kernel))
private def q188xRead15 : Source := ((Grid.aux41472.dphi.append 256 Grid.aux27648.dphi).append 512 (Grid.aux36864.dphi.append 256 Grid.aux73728.dphi))
private theorem q188xRead15Ok : q188xRead15.Valid 1024 Sample.dphi := ((Grid.certified41472.dphi.append Grid.certified27648.dphi).append (Grid.certified36864.dphi.append Grid.certified73728.dphi))
private def q188xRead16 : Source := (q188xRead15.block 22 0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021)
private theorem q188xRead16Ok : q188xRead16.Valid 22 Sample.dphi := (q188xRead15Ok.block (m:=22) (code:=0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021) (by decide +kernel))
private def q188xRead17 : Source := (q188xRead15.block 22 0x313021602160216021602160216021602160216012302160216012302160216012301230123002200220022)
private theorem q188xRead17Ok : q188xRead17.Valid 22 Sample.dphi := (q188xRead15Ok.block (m:=22) (code:=0x313021602160216021602160216021602160216012302160216012302160216012301230123002200220022) (by decide +kernel))
private def q188xRead18 : Source := (((Grid.aux64512.phi.append 256 Grid.aux70656.phi).append 512 (Grid.aux73728.phi.append 256 Grid.aux76800.phi)).append 1024 (Grid.aux82944.phi.append 256 Grid.aux89088.phi))
private theorem q188xRead18Ok : q188xRead18.Valid 1536 Sample.phi := (((Grid.certified64512.phi.append Grid.certified70656.phi).append (Grid.certified73728.phi.append Grid.certified76800.phi)).append (Grid.certified82944.phi.append Grid.certified89088.phi))
private def q188xRead19 : Source := (q188xRead18.block 22 0x59f059f049f039f019f019f009f009f059f059f022b049f049f022b039f039f022b019f009f022b019f009f)
private theorem q188xRead19Ok : q188xRead19.Valid 22 Sample.phi := (q188xRead18Ok.block (m:=22) (code:=0x59f059f049f039f019f019f009f009f059f059f022b049f049f022b039f039f022b019f009f022b019f009f) (by decide +kernel))
private def q188xRead20 : Source := (((Grid.aux64512.dphi.append 256 Grid.aux70656.dphi).append 512 (Grid.aux73728.dphi.append 256 Grid.aux76800.dphi)).append 1024 (Grid.aux82944.dphi.append 256 Grid.aux89088.dphi))
private theorem q188xRead20Ok : q188xRead20.Valid 1536 Sample.dphi := (((Grid.certified64512.dphi.append Grid.certified70656.dphi).append (Grid.certified73728.dphi.append Grid.certified76800.dphi)).append (Grid.certified82944.dphi.append Grid.certified89088.dphi))
private def q188xRead21 : Source := (q188xRead20.block 22 0x59f059f049f039f019f019f009f009f059f059f022b049f049f022b039f039f022b019f009f022b019f009f)
private theorem q188xRead21Ok : q188xRead21.Valid 22 Sample.dphi := (q188xRead20Ok.block (m:=22) (code:=0x59f059f049f039f019f019f009f009f059f059f022b049f049f022b039f039f022b019f009f022b019f009f) (by decide +kernel))
private def q188xRead22 : Source := (q188xRead20.block 22 0x5a005a004a003a001a001a000a000a005a005a0022c04a004a0022c03a003a0022c01a000a0022c01a000a0)
private theorem q188xRead22Ok : q188xRead22.Valid 22 Sample.dphi := (q188xRead20Ok.block (m:=22) (code:=0x5a005a004a003a001a001a000a000a005a005a0022c04a004a0022c03a003a0022c01a000a0022c01a000a0) (by decide +kernel))
private def q188xRead23 : Source := ((Grid.aux41472.sinc.append 256 Grid.aux27648.sinc).append 512 (Grid.aux36864.sinc.append 256 Grid.aux73728.sinc))
private theorem q188xRead23Ok : q188xRead23.Valid 1024 Sample.sinc := ((Grid.certified41472.sinc.append Grid.certified27648.sinc).append (Grid.certified36864.sinc.append Grid.certified73728.sinc))
private def q188xRead24 : Source := (q188xRead23.block 22 0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021)
private theorem q188xRead24Ok : q188xRead24.Valid 22 Sample.sinc := (q188xRead23Ok.block (m:=22) (code:=0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021) (by decide +kernel))
private def q188xRead25 : Source := (((Grid.aux64512.sinc.append 256 Grid.aux70656.sinc).append 512 (Grid.aux73728.sinc.append 256 Grid.aux76800.sinc)).append 1024 (Grid.aux82944.sinc.append 256 Grid.aux89088.sinc))
private theorem q188xRead25Ok : q188xRead25.Valid 1536 Sample.sinc := (((Grid.certified64512.sinc.append Grid.certified70656.sinc).append (Grid.certified73728.sinc.append Grid.certified76800.sinc)).append (Grid.certified82944.sinc.append Grid.certified89088.sinc))
private def q188xRead26 : Source := (q188xRead25.block 22 0x5a005a004a003a001a001a000a000a005a005a0022c04a004a0022c03a003a0022c01a000a0022c01a000a0)
private theorem q188xRead26Ok : q188xRead26.Valid 22 Sample.sinc := (q188xRead25Ok.block (m:=22) (code:=0x5a005a004a003a001a001a000a000a005a005a0022c04a004a0022c03a003a0022c01a000a0022c01a000a0) (by decide +kernel))
private def q188xRead27 : Source := ((Grid.aux41472.th.append 256 Grid.aux27648.th).append 512 (Grid.aux36864.th.append 256 Grid.aux73728.th))
private theorem q188xRead27Ok : q188xRead27.Valid 1024 Sample.th := ((Grid.certified41472.th.append Grid.certified27648.th).append (Grid.certified36864.th.append Grid.certified73728.th))
private def q188xRead28 : Source := (q188xRead27.block 22 0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021)
private theorem q188xRead28Ok : q188xRead28.Valid 22 Sample.th := (q188xRead27Ok.block (m:=22) (code:=0x312021502150215021502150215021502150215012202150215012202150215012201220122002100210021) (by decide +kernel))
private def q188xRead29 : Source := (((Grid.aux64512.th.append 256 Grid.aux70656.th).append 512 (Grid.aux73728.th.append 256 Grid.aux76800.th)).append 1024 (Grid.aux82944.th.append 256 Grid.aux89088.th))
private theorem q188xRead29Ok : q188xRead29.Valid 1536 Sample.th := (((Grid.certified64512.th.append Grid.certified70656.th).append (Grid.certified73728.th.append Grid.certified76800.th)).append (Grid.certified82944.th.append Grid.certified89088.th))
private def q188xRead30 : Source := (q188xRead29.block 22 0x5a005a004a003a001a001a000a000a005a005a0022c04a004a0022c03a003a0022c01a000a0022c01a000a0)
private theorem q188xRead30Ok : q188xRead30.Valid 22 Sample.th := (q188xRead29Ok.block (m:=22) (code:=0x5a005a004a003a001a001a000a000a005a005a0022c04a004a0022c03a003a0022c01a000a0022c01a000a0) (by decide +kernel))
private def q188xRead31 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q188xRead31Ok : q188xRead31.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q188xRead32 : Source := (q188xRead31.block 22 0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000)
private theorem q188xRead32Ok : q188xRead32.Valid 22 Sample.v := (q188xRead31Ok.block (m:=22) (code:=0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000) (by decide +kernel))
private def q188xRead33 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q188xRead33Ok : q188xRead33.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q188xRead34 : Source := (q188xRead33.block 22 0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000)
private theorem q188xRead34Ok : q188xRead34.Valid 22 Sample.U := (q188xRead33Ok.block (m:=22) (code:=0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000) (by decide +kernel))
private def q188xRead35 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q188xRead35Ok : q188xRead35.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q188xRead36 : Source := (q188xRead35.block 22 0x801080106010401020102010001000108010801080106010601060104010401040102010001040102010001)
private theorem q188xRead36Ok : q188xRead36.Valid 22 Sample.U := (q188xRead35Ok.block (m:=22) (code:=0x801080106010401020102010001000108010801080106010601060104010401040102010001040102010001) (by decide +kernel))
private def q188xRead37 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q188xRead37Ok : q188xRead37.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q188xRead38 : Source := (q188xRead37.block 22 0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000)
private theorem q188xRead38Ok : q188xRead38.Valid 22 Sample.U := (q188xRead37Ok.block (m:=22) (code:=0x800080006000400020002000000000008000800080006000600060004000400040002000000040002000000) (by decide +kernel))
private def q188xRead39 : Source := (q188xRead37.block 22 0x801080106010401020102010001000108010801080106010601060104010401040102010001040102010001)
private theorem q188xRead39Ok : q188xRead39.Valid 22 Sample.U := (q188xRead37Ok.block (m:=22) (code:=0x801080106010401020102010001000108010801080106010601060104010401040102010001040102010001) (by decide +kernel))
private def q188xRead40 : Source := (Grid.page0.discount.pull 22 0x824120904821f2087c3e0f2087c1e410f83c82412087c3e1f)
private theorem q188xRead40Ok : q188xRead40.Valid 22 Sample.v :=
  (Grid.verified0.1.pullFull 22 0x824120904821f2087c3e0f2087c1e410f83c82412087c3e1f)
private def q188xRead41 : Source := (Grid.page0.discount.pull 22 0x1205028140a00028000400068080009010001008040000001)
private theorem q188xRead41Ok : q188xRead41.Valid 22 Sample.v :=
  (Grid.verified0.1.pullFull 22 0x1205028140a00028000400068080009010001008040000001)
def q188xInput : Cubes := ⟨⟨⟨packedWord(22,43,288248518093570048,0x300000000006000000000090000000000c0000000000c000000000180000000000000000000000000000003000000000060000000000c00000000012000000000240000000004800000000060000000000c000000000180000000001800000000000000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(22,43,288250167361011712,0x300000000006000000000090000000000c0000000000c000000000180000000000000000000000000000003000000000060000000000c00000000012000000000240000000004800000000060000000000c000000000180000000001800000000000000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(22,32,288230382748781510,0xc49ba5e40000000000000000c49ba5e40000000000000000c49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e4),true⟩,⟨packedWord(22,0,288230389345851278,0x0),true⟩⟩,⟨⟨packedWord(22,52,289056040664694784,0x8c9d0000000002edf0000000002edf0000000002edf0000000002edf0000000002edf0000000002edf0000000002edf0000000002edf0000000002edf00000000000000000000002edf0000000002edf00000000000000000000002edf0000000002edf000000000000000000000000000000000000000000000000176f800000000176f800000000176f800000000),true⟩,⟨packedWord(22,53,289880605666050048,0x232740000000005dbe0000000002edf000000000176f8000000000bb7c0000000005dbe0000000002edf000000000176f8000000000bb7c0000000005dbe0000000000000000000000176f8000000000bb7c00000000000000000000002edf000000000176f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(22,39,288230376151711744,0x4000000000800000000100000000020000000000000000000800000000000000000010000000000000000000000000000080000000000000000000000000000400000000000000000020000000004000000000800000000000000000000000000000000000000),true⟩,⟨packedWord(22,39,288230513590665216,0x30000000006000000000c00000000180000000030000000002000000000c00000000080000000010000000000000000000c00000000080000000000000000006000000000400000000000000000030000000006000000000c00000000080000000010000000002000000000),true⟩⟩⟩
def q188xLeaf : LeafData := ⟨⟨⟨q188xRead2,q188xRead4⟩,⟨⟨packedWord(22,31,288230379372937216,0xc0000000000000000000000600000000000000000000003000000060000000c000000180000003000000060000000),true⟩,⟨q188xRead5,q188xRead6⟩⟩,⟨⟨packedWord(22,0,288232807371636736,0x0),true⟩,⟨q188xRead7,q188xRead8⟩⟩,⟨packedWord(22,0,288322002120688299,0x0),packedWord(22,46,288352544110353325,0xde38e38f58b378e38e3d62cde38e38f58b378e38e3d62cde38e38f58b378e38e3d62cde38e38f58b378e38e3d62cde38e38f58b378e38e3d62c00000000000378e38e3d62cde38e38f58b000000000000de38e38f58b378e38e3d62c000000000000000000000000000000000000000000000000000000000000000000000)⟩,⟨q188xRead10,q188xRead12⟩,⟨⟨q188xRead14,⟨q188xRead16,q188xRead17⟩⟩,⟨q188xRead19,⟨q188xRead21,q188xRead22⟩⟩⟩,⟨q188xRead24,q188xRead26⟩,⟨q188xRead28,q188xRead30⟩,⟨⟨packedWord(22,23,288231475663339520,0x3401f68000000000040000a4001a500034a00843401086800000000000000000000008000010000000000520000a40000000000900017a00064000fb40276d2),packedWord(22,39,288231475801927151,0x28a8a07a3e515140f47ca2a281e8f9454503d1f28a8a07a3e515140f47ca2a281e8f9454503d1f28a8a07a3e515140f47c0000000001454503d1f28a8a07a3e009e0e36e3a2a281e8f9454503d1f06d728f613d15140f47ca2a281e8f836b947b09e8a8a07a3e515140f47c)⟩,⟨packedWord(22,45,288274065527399193,0x204e7843f4010273c21fa008139e10fd00409cf087e80204e7843f4010273c21fa008139e10fd00409cf087e80204e7843f4010273c21fa000c7c4277bfc409cf087e80204e7843f400000000000008139e10fd00409cf087e803887af9fe1170273c21fa008139e10fd00710f5f3fc22e04e7843f4010273c21fa00),packedWord(22,47,288291559477859943,0x374dab8d53bf6f054ce3876ede0a8263b05bbc143321892b78210f33fe2ef0421e67fc5de000ab64347bc00156c868f782a671c3b76f054ce3876e00112166f727bc1504c760b7782a098ec16800000000000de0a1990c495bc1433218929bbb894cfac43777020b3bbf6eed6fadd264ddda31ad573dbba545cbb1b376c31be26a5)⟩,⟨packedWord(22,29,288230376454484921,0x3cb0e371e5871b8f2c38dc964ff6a4b27fb536dd3cb9b6e9e5c7961c6e3cb0e37ccf2b420f2c38dc7961c6f99e56841e5871b8f2c38df33cad0999e5684ccf2b4266795a1333cad0999e5684),packedWord(22,31,288230376518124017,0x15d3484d2ba6909a574d2134ae9a42695d3484d2ba6909a574d2134ae9a42695d3484d82dd5f90574d2134ae9a426c16eafc82ba6909a574d21360b757e4416eafc882dd5f909178475922f08eb245e11d6)⟩,⟨packedWord(22,40,288230376151711744,0xfedc886d7f00000000000000000000ff2b26e4d800000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(22,43,288243757029148255,0x1042086a35be1519b77884c2a336ef10985466dde212dba53c6258db74a78c4b19d84f52d79b3b09ea5af370a8cdbbc4261519b7788456e2b736f3185466dde2130a8cdbbc422b715b9b798c2a336ef10985466dde2115b8adcdbcc2b715b9b79856e2b736f3000000000000000000000000000000000),true⟩⟩⟩,⟨⟨q188xRead32,none⟩,⟨⟨q188xRead34,q188xRead36⟩,⟨q188xRead38,q188xRead39⟩,q188xRead40,q188xRead41,⟨packedWord(22,15,288231475663339561,0x1220c607378e6f82810500000000000000244048809106300c6018c0e6f82800c60737c140),packedWord(22,17,288231475663339708,0x14383778815e40af9237491b800000000000000a1c050e028706ef037781bbc40af923703778815f246e)⟩,⟨packedWord(22,24,288233595896593250,0xab4639ab4639a972d7a1d345823791823791000000000000ab4639ab4639ab4639a972d7a972d7a972d7a1d345a1d345a1d345823791000000a1d345823791000000),packedWord(22,24,288233595898478960,0xab4647ab4647a972e4a1d35182379b82379b000000000000ab4647ab4647ab4647a972e4a972e4a972e4a1d351a1d351a1d35182379b000000a1d35182379b000000)⟩,⟨packedWord(22,22,288233595905127318,0xa5fba297ee8a43b4e73b607e6f15f9bc500000000000a5fba297ee8a5fba290ed3a43b4e90ed39ced8273b609ced81f9bc500000273b607e6f1400000),packedWord(22,22,288233595907013038,0xa5fbae97eeba43b5a73b637e6f21f9bc800000000000a5fbae97eeba5fbae90ed6a43b5a90ed69ced8e73b639ced8df9bc800000273b637e6f2000000)⟩⟩,⟨⟨packedWord(22,29,288230376454484921,0x3cb0e371e5871b8f2c38dc964ff6a4b27fb536dd3cb9b6e9e5c7961c6e3cb0e37ccf2b420f2c38dc7961c6f99e56841e5871b8f2c38df33cad0999e5684ccf2b4266795a1333cad0999e5684),packedWord(22,31,288230376518124017,0x15d3484d2ba6909a574d2134ae9a42695d3484d2ba6909a574d2134ae9a42695d3484d82dd5f90574d2134ae9a426c16eafc82ba6909a574d21360b757e4416eafc882dd5f909178475922f08eb245e11d6),packedWord(22,30,288230376483278451,0x95a8ad6256a2b5895a8ad62895b21ca256c872fd292dcbf4a4b7256a2b5895a8ad699c7154c95a8ad6256a2b5a671c553256a2b5895a8ad699c7154e671c55399c7154de22aa90788aaa41e22aa90),packedWord(22,30,288230376483278452,0x95a8ad6256a2b5895a8ad62895b21ca256c872fd292dcbf4a4b7256a2b5895a8ad699c7154c95a8ad6256a2b5a671c553256a2b5895a8ad699c7154e671c55399c7154de22aa90788aaa41e22aa90)⟩,⟨packedWord(22,35,288230424399567795,0x1954125706cfe445a961cc3588ac3986b1180782216300f0442c4000000000000000004771f997632a824ae06550495c23b8fccbb367f222d46cfe445a91dc7e65dac3986b118078221628ee3f32ed61cc3588c03c110b1),packedWord(22,37,288230434007042213,0xc1db6f98860edb7cc43076dbe62183b6df310c1db6f98860edb7cc43076dbe62183b6df310c1db6f9889c34ec05fb076dbe62183b6df3113869d80bf60edb7cc43076dbe62270d3b017f3869d80bf9c34ec05fa61875047130c3a82389861d411c),packedWord(22,35,288230428768334256,0x35ca0113883867ab793bc47829aec25cc875d84b990edb7448c43b6e891885ae50089c35ca01138f6e070dad070cf56f20e19eade7b70386d69de23c14d3bc47829bdb81c36b7b70386d6f6e070dad43ae83916875d0722d0eba0e45),packedWord(22,35,288230428768334257,0x35ca0113883867ab793bc47829aec25cc875d84b990edb7448c43b6e891885ae50089c35ca01138f6e070dad070cf56f20e19eade7b70386d69de23c14d3bc47829bdb81c36b7b70386d6f6e070dad43ae83916875d0722d0eba0e45)⟩,⟨packedWord(22,19,288231475662889226,0x36d4a6da94d96d5a1d82ab3d5567a00000000036d4a6da94db529b2dab65b56cb6ad0ec1a1d8343b05567a00001a1d82ab3d00000),packedWord(22,17,288231475663239051,0x30f018780c20d5d3c261cd30e60000000030f018780c3c06106b0835841aba785d3c2e9e130e600005d3c261cc0000),packedWord(22,18,288231475663126820,0xcf34b3cd2cd69b1584a15e28578000000000cf34b3cd2cf34b35a6cd69b35a6c56131584c56128578000031584a15e00000),packedWord(22,18,288231475663126821,0xcf34b3cd2cd69b1584a15e28578000000000cf34b3cd2cf34b35a6cd69b35a6c56131584c56128578000031584a15e00000)⟩,⟨packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0)⟩,⟨packedWord(22,28,288231475465885813,0xbba8adebbc5796b9eb7aeb19cc128e4a72b8e4a72b00000000000000bbc5796bbc5796bc09f33b9eb7aeb9eb7aebb1cdfab19cc12b19cc12b6f5265a45677450e57ddb6f5265a45677450e57dd),packedWord(22,25,288231475638207944,0x2fb33477e89dabd9bdfdb19a1a53d5e129eaf00000000000002fd13b57e89dabf80fadecdefef66f7f7d589fb633435b19a1aebdd7f54ab425fcdec5c4aa8a7e96305fcdc8),packedWord(22,27,288231475590098589,0x22bb961458d1398a02415083efc1aa8d53b551aa7000000000000022c689cc58d1398b6622b140482a280905456d0f2841f7e1083efc21fa19a3d5aced3f91ed70e8dd49df86071972745),packedWord(22,27,288231475590098590,0x22bb961458d1398a02415083efc1aa8d53b551aa7000000000000022c689cc58d1398b6622b140482a280905456d0f2841f7e1083efc21fa19a3d5aced3f91ed70e8dd49df86071972745)⟩⟩,⟨packedWord(22,24,288233595896593250,0xab4639ab4639a972d7a1d345823791823791000000000000ab4639ab4639ab4639a972d7a972d7a972d7a1d345a1d345a1d345823791000000a1d345823791000000),packedWord(22,22,288233595907013038,0xa5fbae97eeba43b5a73b637e6f21f9bc800000000000a5fbae97eeba5fbae90ed6a43b5a90ed69ced8e73b639ced8df9bc800000273b637e6f2000000),packedWord(22,23,288233595903250502,0x2a304554608aa6f7833efe7601b23c03647000000000002a304554608aa8c1154def069bde0d37bc19f7f3b3efe767dfcec036470000013efe7601b23800000),packedWord(22,23,288233595903250503,0x2a304554608aa6f7833efe7601b23c03647000000000002a304554608aa8c1154def069bde0d37bc19f7f3b3efe767dfcec036470000013efe7601b23800000)⟩,⟨packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0)⟩,⟨⟨packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0)⟩,⟨packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0)⟩,packedWord(22,0,288230376151711744,0x0),packedWord(22,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q188xLeafValid : q188xLeaf.Valid 22 := ⟨⟨⟨q188xRead2Ok,q188xRead4Ok⟩,⟨q188xRead5Ok,q188xRead6Ok⟩,⟨q188xRead7Ok,q188xRead8Ok⟩,⟨q188xRead10Ok,q188xRead12Ok⟩,⟨⟨q188xRead14Ok,⟨q188xRead16Ok,q188xRead17Ok⟩⟩,⟨q188xRead19Ok,⟨q188xRead21Ok,q188xRead22Ok⟩⟩⟩,⟨q188xRead24Ok,q188xRead26Ok⟩,⟨q188xRead28Ok,q188xRead30Ok⟩⟩,⟨⟨q188xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q188xRead34Ok,q188xRead36Ok⟩,⟨q188xRead38Ok,q188xRead39Ok⟩,q188xRead40Ok,q188xRead41Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q188xCheck : Wide.tiny q188xLeaf 22 pMiddleOne .long q188xInput = true := by decide +kernel
theorem q188xDone  : Solved pMiddleOne .long 1 22 q188xInput := Wide.tiny_correct q188xLeafValid q188xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
