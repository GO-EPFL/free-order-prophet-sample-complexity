import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page27
import FreeOrder.FullInfo.AuxGrid.Page31
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile64000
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
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page28
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page31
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
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q190xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q190xRead1Ok : q190xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q190xRead2 : Source := (q190xRead1.block 16 0x800080006000400020000000800080006000600040004000200020000000000)
private theorem q190xRead2Ok : q190xRead2.Valid 16 Sample.v := (q190xRead1Ok.block (m:=16) (code:=0x800080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q190xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q190xRead3Ok : q190xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q190xRead4 : Source := (q190xRead3.block 16 0x800080006000400020000000800080006000600040004000200020000000000)
private theorem q190xRead4Ok : q190xRead4.Valid 16 Sample.v := (q190xRead3Ok.block (m:=16) (code:=0x800080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q190xRead5 : Source := (Grid.page0.discount.pull 16 0x6030180c060302a120a8482a120a8482a12)
private theorem q190xRead5Ok : q190xRead5.Valid 16 Sample.v :=
  (Grid.verified0.1.pullFull 16 0x6030180c060302a120a8482a120a8482a12)
private def q190xRead6 : Source := (Grid.page0.discount.pull 16 0x68341a0d068342c130b04c2c130b04c2c13)
private theorem q190xRead6Ok : q190xRead6.Valid 16 Sample.v :=
  (Grid.verified0.1.pullFull 16 0x68341a0d068342c130b04c2c130b04c2c13)
private def q190xRead7 : Source := (Grid.page9216.discount.append 512 Grid.page8704.discount)
private theorem q190xRead7Ok : q190xRead7.Valid 1024 Sample.v := (Grid.verified9216.1.append Grid.verified8704.1)
private def q190xRead8 : Source := (q190xRead7.block 16 0x361036103610361036103610361007303610073036100730361007303610073)
private theorem q190xRead8Ok : q190xRead8.Valid 16 Sample.v := (q190xRead7Ok.block (m:=16) (code:=0x361036103610361036103610361007303610073036100730361007303610073) (by decide +kernel))
private def q190xRead9 : Source := (q190xRead7.block 16 0x362036203620362036203620362007403620074036200740362007403620074)
private theorem q190xRead9Ok : q190xRead9.Valid 16 Sample.v := (q190xRead7Ok.block (m:=16) (code:=0x362036203620362036203620362007403620074036200740362007403620074) (by decide +kernel))
private def q190xRead10 : Source := ((((Grid.page3072.discount.append 512 Grid.page2560.discount).append 1024 (Grid.page8704.discount.append 512 Grid.page14848.discount)).append 2048 ((Grid.page5632.discount.append 512 Grid.page20992.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page27136.discount))).append 4096 Grid.page17920.discount)
private theorem q190xRead10Ok : q190xRead10.Valid 4608 Sample.v := ((((Grid.verified3072.1.append Grid.verified2560.1).append (Grid.verified8704.1.append Grid.verified14848.1)).append ((Grid.verified5632.1.append Grid.verified20992.1).append (Grid.verified11776.1.append Grid.verified27136.1))).append Grid.verified17920.1)
private def q190xRead11 : Source := (q190xRead10.block 16 0x3610361036103610361036111d40fda0dd40bda09d407da036105da03610073)
private theorem q190xRead11Ok : q190xRead11.Valid 16 Sample.v := (q190xRead10Ok.block (m:=16) (code:=0x3610361036103610361036111d40fda0dd40bda09d407da036105da03610073) (by decide +kernel))
private def q190xRead12 : Source := ((((Grid.page45568.discount.append 512 Grid.page40960.discount).append 1024 (Grid.page51712.discount.append 512 Grid.page47104.discount)).append 2048 ((Grid.page57856.discount.append 512 Grid.page53248.discount).append 1024 (Grid.page64000.discount.append 512 Grid.page59392.discount))).append 4096 (((Grid.page70144.discount.append 512 Grid.page65536.discount).append 1024 (Grid.page36352.discount.append 512 Grid.page42496.discount)).append 2048 ((Grid.page48640.discount.append 512 Grid.page54784.discount).append 1024 (Grid.page60928.discount.append 512 Grid.page24064.discount))))
private theorem q190xRead12Ok : q190xRead12.Valid 8192 Sample.v := ((((Grid.verified45568.1.append Grid.verified40960.1).append (Grid.verified51712.1.append Grid.verified47104.1)).append ((Grid.verified57856.1.append Grid.verified53248.1).append (Grid.verified64000.1.append Grid.verified59392.1))).append (((Grid.verified70144.1.append Grid.verified65536.1).append (Grid.verified36352.1.append Grid.verified42496.1)).append ((Grid.verified48640.1.append Grid.verified54784.1).append (Grid.verified60928.1.append Grid.verified24064.1))))
private def q190xRead13 : Source := (q190xRead12.block 16 0x1fed1dea1bea19ea17ea15ea13d711dd0fd70ddd0bd709dd07d705dd03d701dd)
private theorem q190xRead13Ok : q190xRead13.Valid 16 Sample.v := (q190xRead12Ok.block (m:=16) (code:=0x1fed1dea1bea19ea17ea15ea13d711dd0fd70ddd0bd709dd07d705dd03d701dd) (by decide +kernel))
private def q190xRead14 : Source := ((Grid.aux27648.phi.append 256 Grid.aux32256.phi).append 512 (Grid.aux36864.phi.append 256 Grid.aux73728.phi))
private theorem q190xRead14Ok : q190xRead14.Valid 1024 Sample.phi := ((Grid.certified27648.phi.append Grid.certified32256.phi).append (Grid.certified36864.phi.append Grid.certified73728.phi))
private def q190xRead15 : Source := (q190xRead14.block 16 0x312021502150215021502150128002201280022012800220128002201280022)
private theorem q190xRead15Ok : q190xRead15.Valid 16 Sample.phi := (q190xRead14Ok.block (m:=16) (code:=0x312021502150215021502150128002201280022012800220128002201280022) (by decide +kernel))
private def q190xRead16 : Source := ((Grid.aux27648.dphi.append 256 Grid.aux32256.dphi).append 512 (Grid.aux36864.dphi.append 256 Grid.aux73728.dphi))
private theorem q190xRead16Ok : q190xRead16.Valid 1024 Sample.dphi := ((Grid.certified27648.dphi.append Grid.certified32256.dphi).append (Grid.certified36864.dphi.append Grid.certified73728.dphi))
private def q190xRead17 : Source := (q190xRead16.block 16 0x312021502150215021502150128002201280022012800220128002201280022)
private theorem q190xRead17Ok : q190xRead17.Valid 16 Sample.dphi := (q190xRead16Ok.block (m:=16) (code:=0x312021502150215021502150128002201280022012800220128002201280022) (by decide +kernel))
private def q190xRead18 : Source := (q190xRead16.block 16 0x313021602160216021602160129002301290023012900230129002301290023)
private theorem q190xRead18Ok : q190xRead18.Valid 16 Sample.dphi := (q190xRead16Ok.block (m:=16) (code:=0x313021602160216021602160129002301290023012900230129002301290023) (by decide +kernel))
private def q190xRead19 : Source := (((Grid.aux64256.phi.append 256 Grid.aux64512.phi).append 512 (Grid.aux70656.phi.append 256 Grid.aux73728.phi)).append 1024 ((Grid.aux76800.phi.append 256 Grid.aux82944.phi).append 512 Grid.aux89088.phi))
private theorem q190xRead19Ok : q190xRead19.Valid 1792 Sample.phi := (((Grid.certified64256.phi.append Grid.certified64512.phi).append (Grid.certified70656.phi.append Grid.certified73728.phi)).append ((Grid.certified76800.phi.append Grid.certified82944.phi).append Grid.certified89088.phi))
private def q190xRead20 : Source := (q190xRead19.block 16 0x69f069f059f049f029f019f032b0125032b0125032b0125029f0125019f008d)
private theorem q190xRead20Ok : q190xRead20.Valid 16 Sample.phi := (q190xRead19Ok.block (m:=16) (code:=0x69f069f059f049f029f019f032b0125032b0125032b0125029f0125019f008d) (by decide +kernel))
private def q190xRead21 : Source := (((Grid.aux64256.dphi.append 256 Grid.aux64512.dphi).append 512 (Grid.aux70656.dphi.append 256 Grid.aux73728.dphi)).append 1024 ((Grid.aux76800.dphi.append 256 Grid.aux82944.dphi).append 512 Grid.aux89088.dphi))
private theorem q190xRead21Ok : q190xRead21.Valid 1792 Sample.dphi := (((Grid.certified64256.dphi.append Grid.certified64512.dphi).append (Grid.certified70656.dphi.append Grid.certified73728.dphi)).append ((Grid.certified76800.dphi.append Grid.certified82944.dphi).append Grid.certified89088.dphi))
private def q190xRead22 : Source := (q190xRead21.block 16 0x69f069f059f049f029f019f032b0125032b0125032b0125029f0125019f008d)
private theorem q190xRead22Ok : q190xRead22.Valid 16 Sample.dphi := (q190xRead21Ok.block (m:=16) (code:=0x69f069f059f049f029f019f032b0125032b0125032b0125029f0125019f008d) (by decide +kernel))
private def q190xRead23 : Source := (q190xRead21.block 16 0x6a006a005a004a002a001a0032c0126032c0126032c012602a0012601a0008e)
private theorem q190xRead23Ok : q190xRead23.Valid 16 Sample.dphi := (q190xRead21Ok.block (m:=16) (code:=0x6a006a005a004a002a001a0032c0126032c0126032c012602a0012601a0008e) (by decide +kernel))
private def q190xRead24 : Source := ((Grid.aux27648.sinc.append 256 Grid.aux32256.sinc).append 512 (Grid.aux36864.sinc.append 256 Grid.aux73728.sinc))
private theorem q190xRead24Ok : q190xRead24.Valid 1024 Sample.sinc := ((Grid.certified27648.sinc.append Grid.certified32256.sinc).append (Grid.certified36864.sinc.append Grid.certified73728.sinc))
private def q190xRead25 : Source := (q190xRead24.block 16 0x312021502150215021502150128002201280022012800220128002201280022)
private theorem q190xRead25Ok : q190xRead25.Valid 16 Sample.sinc := (q190xRead24Ok.block (m:=16) (code:=0x312021502150215021502150128002201280022012800220128002201280022) (by decide +kernel))
private def q190xRead26 : Source := (((Grid.aux64256.sinc.append 256 Grid.aux64512.sinc).append 512 (Grid.aux70656.sinc.append 256 Grid.aux73728.sinc)).append 1024 ((Grid.aux76800.sinc.append 256 Grid.aux82944.sinc).append 512 Grid.aux89088.sinc))
private theorem q190xRead26Ok : q190xRead26.Valid 1792 Sample.sinc := (((Grid.certified64256.sinc.append Grid.certified64512.sinc).append (Grid.certified70656.sinc.append Grid.certified73728.sinc)).append ((Grid.certified76800.sinc.append Grid.certified82944.sinc).append Grid.certified89088.sinc))
private def q190xRead27 : Source := (q190xRead26.block 16 0x6a006a005a004a002a001a0032c0126032c0126032c012602a0012601a0008e)
private theorem q190xRead27Ok : q190xRead27.Valid 16 Sample.sinc := (q190xRead26Ok.block (m:=16) (code:=0x6a006a005a004a002a001a0032c0126032c0126032c012602a0012601a0008e) (by decide +kernel))
private def q190xRead28 : Source := ((Grid.aux27648.th.append 256 Grid.aux32256.th).append 512 (Grid.aux36864.th.append 256 Grid.aux73728.th))
private theorem q190xRead28Ok : q190xRead28.Valid 1024 Sample.th := ((Grid.certified27648.th.append Grid.certified32256.th).append (Grid.certified36864.th.append Grid.certified73728.th))
private def q190xRead29 : Source := (q190xRead28.block 16 0x312021502150215021502150128002201280022012800220128002201280022)
private theorem q190xRead29Ok : q190xRead29.Valid 16 Sample.th := (q190xRead28Ok.block (m:=16) (code:=0x312021502150215021502150128002201280022012800220128002201280022) (by decide +kernel))
private def q190xRead30 : Source := (((Grid.aux64256.th.append 256 Grid.aux64512.th).append 512 (Grid.aux70656.th.append 256 Grid.aux73728.th)).append 1024 ((Grid.aux76800.th.append 256 Grid.aux82944.th).append 512 Grid.aux89088.th))
private theorem q190xRead30Ok : q190xRead30.Valid 1792 Sample.th := (((Grid.certified64256.th.append Grid.certified64512.th).append (Grid.certified70656.th.append Grid.certified73728.th)).append ((Grid.certified76800.th.append Grid.certified82944.th).append Grid.certified89088.th))
private def q190xRead31 : Source := (q190xRead30.block 16 0x6a006a005a004a002a001a0032c0126032c0126032c012602a0012601a0008e)
private theorem q190xRead31Ok : q190xRead31.Valid 16 Sample.th := (q190xRead30Ok.block (m:=16) (code:=0x6a006a005a004a002a001a0032c0126032c0126032c012602a0012601a0008e) (by decide +kernel))
private def q190xRead32 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q190xRead32Ok : q190xRead32.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q190xRead33 : Source := (q190xRead32.block 16 0x800080006000400020000000800080006000600040004000200020000000000)
private theorem q190xRead33Ok : q190xRead33.Valid 16 Sample.v := (q190xRead32Ok.block (m:=16) (code:=0x800080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q190xRead34 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q190xRead34Ok : q190xRead34.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q190xRead35 : Source := (q190xRead34.block 16 0x800080006000400020000000800080006000600040004000200020000000000)
private theorem q190xRead35Ok : q190xRead35.Valid 16 Sample.U := (q190xRead34Ok.block (m:=16) (code:=0x800080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q190xRead36 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q190xRead36Ok : q190xRead36.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q190xRead37 : Source := (q190xRead36.block 16 0x801080106010401020100010801080106010601040104010201020100010001)
private theorem q190xRead37Ok : q190xRead37.Valid 16 Sample.U := (q190xRead36Ok.block (m:=16) (code:=0x801080106010401020100010801080106010601040104010201020100010001) (by decide +kernel))
private def q190xRead38 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q190xRead38Ok : q190xRead38.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q190xRead39 : Source := (q190xRead38.block 16 0x800080006000400020000000800080006000600040004000200020000000000)
private theorem q190xRead39Ok : q190xRead39.Valid 16 Sample.U := (q190xRead38Ok.block (m:=16) (code:=0x800080006000400020000000800080006000600040004000200020000000000) (by decide +kernel))
private def q190xRead40 : Source := (q190xRead38.block 16 0x801080106010401020100010801080106010601040104010201020100010001)
private theorem q190xRead40Ok : q190xRead40.Valid 16 Sample.U := (q190xRead38Ok.block (m:=16) (code:=0x801080106010401020100010801080106010601040104010201020100010001) (by decide +kernel))
private def q190xRead41 : Source := (Grid.page0.discount.pull 16 0x432190c86432190c75431d50c75431d50c75)
private theorem q190xRead41Ok : q190xRead41.Valid 16 Sample.v :=
  (Grid.verified0.1.pullFull 16 0x432190c86432190c75431d50c75431d50c75)
def q190xInput : Cubes := ⟨⟨⟨packedWord(16,43,288248518093570048,0xc000000000180000000002400000000030000000000300000000000000000000300000000006000000000090000000001200000000018000000000300000000003000000000060000000000000000000000000000000),true⟩,⟨packedWord(16,43,288250167361011712,0xc000000000180000000002400000000030000000000300000000000000000000300000000006000000000090000000001200000000018000000000300000000003000000000060000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(16,33,288230382748781510,0x24dd2f1acc49ba5e49374bc6b3126e97924dd2f1acc49ba5e49374bc6b3126e97924dd2f1acc49ba5e4),true⟩,⟨packedWord(16,31,288230387696583836,0xc49ba5e589374bcb126e979624dd2f2c49ba5e589374bcb126e97900000000c49ba5e400000003126e97900000000c49ba5e400000003126e97900000000),true⟩⟩,⟨⟨packedWord(16,52,289056040664694784,0x8c9d0000000002edf0000000002edf0000000002edf0000000002edf0000000002edf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(16,53,289880605666050048,0x8c9d000000000176f8000000000bb7c0000000005dbe0000000002edf000000000176f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(16,0,288230925907525632,0x0),true⟩,⟨packedWord(16,0,288231475663339520,0x0),true⟩⟩⟩
def q190xLeaf : LeafData := ⟨⟨⟨q190xRead2,q190xRead4⟩,⟨⟨packedWord(16,32,288230379372937216,0x90000000600000009000000060000000900000006000000090000000600000009000000060000000),true⟩,⟨q190xRead5,q190xRead6⟩⟩,⟨⟨packedWord(16,37,288232807371636736,0x112000000000000000044800000000000000011200000000000000004480000000000000001120000000),true⟩,⟨q190xRead8,q190xRead9⟩⟩,⟨packedWord(16,44,288322002120688299,0xbe79e79edd000000000000be79e79edd000000000000be79e79edd000000000000be79e79edd000000000000be79e79edd0),packedWord(16,47,288335091544830076,0x8edb6db782bb1db6db6f05763b6db6de0aec76db6dbc15d8edb6db782bb1db6db6f0574000000000000fdf7df7eb310000000000003f7df7dfacc4000000000000fdf7df7eb310000000000003f7df7dfacc4000000000000fdf7df7eb31)⟩,⟨q190xRead11,q190xRead13⟩,⟨⟨q190xRead15,⟨q190xRead17,q190xRead18⟩⟩,⟨q190xRead20,⟨q190xRead22,q190xRead23⟩⟩⟩,⟨q190xRead25,q190xRead27⟩,⟨q190xRead29,q190xRead31⟩,⟨⟨packedWord(16,23,288231475663339520,0xd007da0000000000100002900069401086800000000000000000000000000020000000000b2000024003840000bd),packedWord(16,39,288231475664874864,0xa2b2d869f74565b0d3ee8acb61a7dd1596c34fba2b2d869f74565b0d3ec00415a03f8000000000014c72eec40006fc8d806db3e96530024d932d3a2b2d869f60bb7be23be8acb61a7dc470586615)⟩,⟨packedWord(16,46,288274082045308155,0x408d8e5ac0790236396b01e408d8e5ac0790236396b01e408d8e5ac0790236396b01e063eb9718cdc7eb884f2a570000000000007b981de40d570fffd129aa46dd02c1835b408d8e5ac07ae54c6c661fb408d8e5ac07998359a33ba0),packedWord(16,47,288282838814143185,0xed138e559629dbcef3ceac13b79d8a0fde1f6f37cd885e0ede523ed46b7dbb9d5ad14e4003ac18bc8607f77236c8180000000000001fdd662bd0c57c2fe7069de07f57050236a5f0ba2344c2efd95c86d7d557c28675ac08bf6527e70cc8)⟩,⟨packedWord(16,29,288230376454484921,0xf2c38dc7961c6e3cb0e372593fda9b6e9e5f33cad0999e5684ccf2b4266795a1333cad0999e5684ccf2b4266795a1333cad0999e5684),packedWord(16,31,288230376518124017,0x574d2134ae9a42695d3484d2ba6909a574d21360b757e4416eafc882dd5f9105babf220b757e4416eafc882dd5f9105babf220b757e4416eafc8)⟩,⟨packedWord(16,40,288230376151711744,0xfeab22ec8bfed8778d05fef9b2270bfed9561c270000000000feeace36e10000000000000000000000000000000000000000),true⟩,⟨packedWord(16,43,288245540166894884,0xd22b850fe51d7b9b2e6fe3af7365cdfc75ee6cb9bf8303e5c0bd8d33f17ab4200000000000117ea6ef8d30000000000045fa9bbe34c0000000000117ea6ef8d30000000000045fa9bbe34c0000000000117ea6ef8d3),true⟩⟩⟩,⟨⟨q190xRead33,none⟩,⟨⟨q190xRead35,q190xRead37⟩,⟨q190xRead39,q190xRead40⟩,q190xRead41,q190xRead5,⟨packedWord(16,15,288231475663339561,0x4883181cdf050000000000122024418c03181cde39be0a04140),packedWord(16,17,288231475663339708,0x50e0dde2057c91b800000000014380a1c1bbc0dde2057902be48dd246e)⟩,⟨packedWord(16,24,288233595896593250,0xab4639ab4639a972d7a1d345823791000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000000000),packedWord(16,24,288233595898478960,0xab4647ab4647a972e4a1d35182379b000000ab4647ab4647a972e4a972e4a1d351a1d35182379b82379b000000000000)⟩,⟨packedWord(16,22,288233595905127318,0xa5fba297ee8a43b4e73b607e6f1400000a5fba297ee8a43b4e90ed39ced8273b607e6f15f9bc500000000000),packedWord(16,22,288233595907013038,0xa5fbae97eeba43b5a73b637e6f2000000a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc800000000000)⟩⟩,⟨⟨packedWord(16,29,288230376454484921,0xf2c38dc7961c6e3cb0e372593fda9b6e9e5f33cad0999e5684ccf2b4266795a1333cad0999e5684ccf2b4266795a1333cad0999e5684),packedWord(16,31,288230376518124017,0x574d2134ae9a42695d3484d2ba6909a574d21360b757e4416eafc882dd5f9105babf220b757e4416eafc882dd5f9105babf220b757e4416eafc8),packedWord(16,30,288230376483278451,0x95a8ad6256a2b5895a8ad62895b21cbf4a4b799c7154e671c55399c7154e671c55399c7154e671c55399c7154e671c55399c7154e671c553),packedWord(16,30,288230376483278452,0x95a8ad6256a2b5895a8ad62895b21cbf4a4b799c7154e671c55399c7154e671c55399c7154e671c55399c7154e671c55399c7154e671c553)⟩,⟨packedWord(16,35,288230424399567795,0x6550495c1b3f9116a58730d62300f0442c51dc7e65dc0aa7e14c4771f997702a9f85311dc7e65dc0aa7e14c58730d62302a9f853201e08858c135eb59c),packedWord(16,37,288230434007042213,0x3076dbe62183b6df310c1db6f98860edb7cc43076dbe621eaf6bad4b3869d80bf7abdaeb52ce1a7602fdeaf6bad4b3869d80bf7abdaeb52ce1a7602fdeaf6bad4b3869d80bf),packedWord(16,36,288230428768334256,0x35ca0113841c33d5bc4ef11e0a65d84b990e6dba2462167b331c2491f5bb42067b331c2491f5bb42067b331c2491f5bb42067b331c2491f5bb42067b331c2491f5bb420),packedWord(16,36,288230428768334257,0x35ca0113841c33d5bc4ef11e0a65d84b990e6dba2462167b331c2491f5bb42067b331c2491f5bb42067b331c2491f5bb42067b331c2491f5bb42067b331c2491f5bb420)⟩,⟨packedWord(16,19,288231475662889226,0xdb529b6a5365b568760aacf4000036d4a6da94d96d5b2dab43b068760aacf5559e8000000000),packedWord(16,17,288231475663239051,0xc3c061e03083574f09873000030f018780c20d6106ae9e174f098734c39800000000),packedWord(16,18,288231475663126820,0xcf34b3cd2cd69b1584a15e00000cf34b3cd2cd69b35a6c56131584a15e28578000000000),packedWord(16,18,288231475663126821,0xcf34b3cd2cd69b1584a15e00000cf34b3cd2cd69b35a6c56131584a15e28578000000000)⟩,⟨packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩,⟨packedWord(16,28,288231475465885813,0xbba8adebbc5796b9eb7aeb19cc128e4a72b0000000bc09f33bc09f33bb1cdfabb1cdfab6f5265b6f5265a456774a45677450e57dd50e57dd),packedWord(16,25,288231475638207944,0xbeccd1dfa276af66f7f6c668694f5780000002fe03eb7f01f5beac4fdf5627eebdd7f75eebfaa55a1552ad097f37b0bf9bd8),packedWord(16,27,288231475590098589,0x8aee58516344e6280905420fbf06aa354e00000022d988ac5b31158ada1e515b43ca1fa19a43f43347ab59daf56b3b4fe47b59fc8f6b),packedWord(16,27,288231475590098590,0x8aee58516344e6280905420fbf06aa354e00000022d988ac5b31158ada1e515b43ca1fa19a43f43347ab59daf56b3b4fe47b59fc8f6b)⟩⟩,⟨packedWord(16,24,288233595896593250,0xab4639ab4639a972d7a1d345823791000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000000000),packedWord(16,22,288233595907013038,0xa5fbae97eeba43b5a73b637e6f2000000a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc800000000000),packedWord(16,23,288233595903250502,0xa8c11551822a9bde0cfbf9d806c8e000002a304554608aa6f7834def067dfcecfbf9d806c8f00d91c00000000000),packedWord(16,23,288233595903250503,0xa8c11551822a9bde0cfbf9d806c8e000002a304554608aa6f7834def067dfcecfbf9d806c8f00d91c00000000000)⟩,⟨packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩,⟨⟨packedWord(16,44,288322002120688299,0xbe79e79edd000000000000be79e79edd000000000000be79e79edd000000000000be79e79edd000000000000be79e79edd0),packedWord(16,47,288335091544830076,0x8edb6db782bb1db6db6f05763b6db6de0aec76db6dbc15d8edb6db782bb1db6db6f0574000000000000fdf7df7eb310000000000003f7df7dfacc4000000000000fdf7df7eb310000000000003f7df7dfacc4000000000000fdf7df7eb31),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩,⟨packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩,packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q190xLeafValid : q190xLeaf.Valid 16 := ⟨⟨⟨q190xRead2Ok,q190xRead4Ok⟩,⟨q190xRead5Ok,q190xRead6Ok⟩,⟨q190xRead8Ok,q190xRead9Ok⟩,⟨q190xRead11Ok,q190xRead13Ok⟩,⟨⟨q190xRead15Ok,⟨q190xRead17Ok,q190xRead18Ok⟩⟩,⟨q190xRead20Ok,⟨q190xRead22Ok,q190xRead23Ok⟩⟩⟩,⟨q190xRead25Ok,q190xRead27Ok⟩,⟨q190xRead29Ok,q190xRead31Ok⟩⟩,⟨⟨q190xRead33Ok,(by intro t ht; cases ht)⟩,⟨⟨q190xRead35Ok,q190xRead37Ok⟩,⟨q190xRead39Ok,q190xRead40Ok⟩,q190xRead41Ok,q190xRead5Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q190xCheck : Wide.crossing q190xLeaf 16 pMiddleOne .long q190xInput = true := by decide +kernel
theorem q190xDone  : Solved pMiddleOne .long 1 16 q190xInput := Wide.crossing_correct q190xLeafValid q190xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
