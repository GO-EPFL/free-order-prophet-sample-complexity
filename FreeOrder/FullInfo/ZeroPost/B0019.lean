import FreeOrder.FullInfo.ZeroPostChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page18
import FreeOrder.FullInfo.AuxGrid.Page24
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.HighGrid.Tile61952
import FreeOrder.FullInfo.HighGrid.Tile62976
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile75264
import FreeOrder.FullInfo.HighGrid.Tile81408
import FreeOrder.FullInfo.HighGrid.Tile87552
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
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
import FreeOrder.FullInfo.PriceGrid.Page35
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page38
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page40
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page43
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q19xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q19xRead1Ok : q19xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q19xRead2 : Source := (q19xRead1.block 20 0x8000600040002000000080008000600060004000400020002000000080006000400020000000000)
private theorem q19xRead2Ok : q19xRead2.Valid 20 Sample.v := (q19xRead1Ok.block (m:=20) (code:=0x8000600040002000000080008000600060004000400020002000000080006000400020000000000) (by decide +kernel))
private def q19xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q19xRead3Ok : q19xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q19xRead4 : Source := (q19xRead3.block 20 0x8000600040002000000080008000600060004000400020002000000080006000400020000000000)
private theorem q19xRead4Ok : q19xRead4.Valid 20 Sample.v := (q19xRead3Ok.block (m:=20) (code:=0x8000600040002000000080008000600060004000400020002000000080006000400020000000000) (by decide +kernel))
private def q19xRead5 : Source := (Grid.page0.discount.pull 20 0x20100804020100804020100804020200804020100c04)
private theorem q19xRead5Ok : q19xRead5.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x20100804020100804020100804020200804020100c04)
private def q19xRead6 : Source := (Grid.page0.discount.pull 20 0x28140a05028140a05028140a05028240a05028140e05)
private theorem q19xRead6Ok : q19xRead6.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x28140a05028140a05028140a05028240a05028140e05)
private def q19xRead7 : Source := (((Grid.page10240.discount.slice 237 1).append 1 (Grid.page11264.discount.slice 43 1)).append 2 (Grid.page10240.discount.pull 18 0x1daed76bb5daed76bb5daed76bb5daed76bb5daed))
private theorem q19xRead7Ok : q19xRead7.Valid 20 Sample.v :=
  (((Grid.verified10240.1.slice (i:=237) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.slice (i:=43) (m:=1) (by decide +kernel))).append (Grid.verified10240.1.pullFull 18 0x1daed76bb5daed76bb5daed76bb5daed76bb5daed))
private def q19xRead8 : Source := (((Grid.page10240.discount.slice 238 1).append 1 (Grid.page11264.discount.slice 44 1)).append 2 (Grid.page10240.discount.pull 18 0x1dcee773b9dcee773b9dcee773b9dcee773b9dcee))
private theorem q19xRead8Ok : q19xRead8.Valid 20 Sample.v :=
  (((Grid.verified10240.1.slice (i:=238) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.slice (i:=44) (m:=1) (by decide +kernel))).append (Grid.verified10240.1.pullFull 18 0x1dcee773b9dcee773b9dcee773b9dcee773b9dcee))
private def q19xRead9 : Source := (((Grid.page4096.discount.append 512 Grid.page5120.discount).append 1024 (Grid.page5632.discount.append 512 Grid.page11776.discount)).append 2048 Grid.page17920.discount)
private theorem q19xRead9Ok : q19xRead9.Valid 2560 Sample.v := (((Grid.verified4096.1.append Grid.verified5120.1).append (Grid.verified5632.1.append Grid.verified11776.1)).append Grid.verified17920.1)
private def q19xRead10 : Source := (q19xRead9.block 20 0xed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed09ed07ed05ed00ed022b00ed)
private theorem q19xRead10Ok : q19xRead10.Valid 20 Sample.v := (q19xRead9Ok.block (m:=20) (code:=0xed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed09ed07ed05ed00ed022b00ed) (by decide +kernel))
private def q19xRead11 : Source := ((((Grid.page54784.discount.append 512 Grid.page36352.discount).append 1024 (Grid.page60928.discount.append 512 Grid.page67072.discount)).append 2048 ((Grid.page73216.discount.append 512 Grid.page79360.discount).append 1024 (Grid.page24064.discount.append 512 Grid.page42496.discount))).append 4096 (Grid.page48640.discount.append 512 Grid.page30208.discount))
private theorem q19xRead11Ok : q19xRead11.Valid 5120 Sample.v := ((((Grid.verified54784.1.append Grid.verified36352.1).append (Grid.verified60928.1.append Grid.verified67072.1)).append ((Grid.verified73216.1.append Grid.verified79360.1).append (Grid.verified24064.1.append Grid.verified42496.1))).append (Grid.verified48640.1.append Grid.verified30208.1))
private def q19xRead12 : Source := (q19xRead11.block 20 0x11fb0ffb03fb13fb0dfb05fa09f901fa07f911fa05f90ffa01f90df30bf909f907f905f903f601f9)
private theorem q19xRead12Ok : q19xRead12.Valid 20 Sample.v := (q19xRead11Ok.block (m:=20) (code:=0x11fb0ffb03fb13fb0dfb05fa09f901fa07f911fa05f90ffa01f90df30bf909f907f905f903f601f9) (by decide +kernel))
private def q19xRead13 : Source := ((Grid.aux18432.phi.append 256 Grid.aux36864.phi).append 512 (Grid.aux49152.phi.append 256 Grid.aux24576.phi))
private theorem q19xRead13Ok : q19xRead13.Valid 1024 Sample.phi := ((Grid.certified18432.phi.append Grid.certified36864.phi).append (Grid.certified49152.phi.append Grid.certified24576.phi))
private def q19xRead14 : Source := (q19xRead13.block 20 0x204020402040204020401050306010503060105030601050306020c000600060006000601090006)
private theorem q19xRead14Ok : q19xRead14.Valid 20 Sample.phi := (q19xRead13Ok.block (m:=20) (code:=0x204020402040204020401050306010503060105030601050306020c000600060006000601090006) (by decide +kernel))
private def q19xRead15 : Source := ((Grid.aux18432.dphi.append 256 Grid.aux36864.dphi).append 512 (Grid.aux49152.dphi.append 256 Grid.aux24576.dphi))
private theorem q19xRead15Ok : q19xRead15.Valid 1024 Sample.dphi := ((Grid.certified18432.dphi.append Grid.certified36864.dphi).append (Grid.certified49152.dphi.append Grid.certified24576.dphi))
private def q19xRead16 : Source := (q19xRead15.block 20 0x204020402040204020401050306010503060105030601050306020c000600060006000601090006)
private theorem q19xRead16Ok : q19xRead16.Valid 20 Sample.dphi := (q19xRead15Ok.block (m:=20) (code:=0x204020402040204020401050306010503060105030601050306020c000600060006000601090006) (by decide +kernel))
private def q19xRead17 : Source := (q19xRead15.block 20 0x205020502050205020501060307010603070106030701060307020d0007000700070007010a0007)
private theorem q19xRead17Ok : q19xRead17.Valid 20 Sample.dphi := (q19xRead15Ok.block (m:=20) (code:=0x205020502050205020501060307010603070106030701060307020d0007000700070007010a0007) (by decide +kernel))
private def q19xRead18 : Source := (((Grid.aux63232.phi.append 256 Grid.aux62208.phi).append 512 (Grid.aux69376.phi.append 256 Grid.aux73728.phi)).append 1024 ((Grid.aux75520.phi.append 256 Grid.aux81664.phi).append 512 Grid.aux87808.phi))
private theorem q19xRead18Ok : q19xRead18.Valid 1792 Sample.phi := (((Grid.certified63232.phi.append Grid.certified62208.phi).append (Grid.certified69376.phi.append Grid.certified73728.phi)).append ((Grid.certified75520.phi.append Grid.certified81664.phi).append Grid.certified87808.phi))
private def q19xRead19 : Source := (q19xRead18.block 20 0x6130513041302130013061306130513051304130413021302130013031203120312021301d50013)
private theorem q19xRead19Ok : q19xRead19.Valid 20 Sample.phi := (q19xRead18Ok.block (m:=20) (code:=0x6130513041302130013061306130513051304130413021302130013031203120312021301d50013) (by decide +kernel))
private def q19xRead20 : Source := (((Grid.aux63232.dphi.append 256 Grid.aux62208.dphi).append 512 (Grid.aux69376.dphi.append 256 Grid.aux73728.dphi)).append 1024 ((Grid.aux75520.dphi.append 256 Grid.aux81664.dphi).append 512 Grid.aux87808.dphi))
private theorem q19xRead20Ok : q19xRead20.Valid 1792 Sample.dphi := (((Grid.certified63232.dphi.append Grid.certified62208.dphi).append (Grid.certified69376.dphi.append Grid.certified73728.dphi)).append ((Grid.certified75520.dphi.append Grid.certified81664.dphi).append Grid.certified87808.dphi))
private def q19xRead21 : Source := (q19xRead20.block 20 0x6130513041302130013061306130513051304130413021302130013031203120312021301d50013)
private theorem q19xRead21Ok : q19xRead21.Valid 20 Sample.dphi := (q19xRead20Ok.block (m:=20) (code:=0x6130513041302130013061306130513051304130413021302130013031203120312021301d50013) (by decide +kernel))
private def q19xRead22 : Source := (q19xRead20.block 20 0x6140514041402140014061406140514051404140414021402140014031303130313021401d60014)
private theorem q19xRead22Ok : q19xRead22.Valid 20 Sample.dphi := (q19xRead20Ok.block (m:=20) (code:=0x6140514041402140014061406140514051404140414021402140014031303130313021401d60014) (by decide +kernel))
private def q19xRead23 : Source := ((Grid.aux18432.sinc.append 256 Grid.aux36864.sinc).append 512 (Grid.aux49152.sinc.append 256 Grid.aux24576.sinc))
private theorem q19xRead23Ok : q19xRead23.Valid 1024 Sample.sinc := ((Grid.certified18432.sinc.append Grid.certified36864.sinc).append (Grid.certified49152.sinc.append Grid.certified24576.sinc))
private def q19xRead24 : Source := (q19xRead23.block 20 0x204020402040204020401050306010503060105030601050306020c000600060006000601090006)
private theorem q19xRead24Ok : q19xRead24.Valid 20 Sample.sinc := (q19xRead23Ok.block (m:=20) (code:=0x204020402040204020401050306010503060105030601050306020c000600060006000601090006) (by decide +kernel))
private def q19xRead25 : Source := (((Grid.aux63232.sinc.append 256 Grid.aux62208.sinc).append 512 (Grid.aux69376.sinc.append 256 Grid.aux73728.sinc)).append 1024 ((Grid.aux75520.sinc.append 256 Grid.aux81664.sinc).append 512 Grid.aux87808.sinc))
private theorem q19xRead25Ok : q19xRead25.Valid 1792 Sample.sinc := (((Grid.certified63232.sinc.append Grid.certified62208.sinc).append (Grid.certified69376.sinc.append Grid.certified73728.sinc)).append ((Grid.certified75520.sinc.append Grid.certified81664.sinc).append Grid.certified87808.sinc))
private def q19xRead26 : Source := (q19xRead25.block 20 0x6140514041402140014061406140514051404140414021402140014031303130313021401d60014)
private theorem q19xRead26Ok : q19xRead26.Valid 20 Sample.sinc := (q19xRead25Ok.block (m:=20) (code:=0x6140514041402140014061406140514051404140414021402140014031303130313021401d60014) (by decide +kernel))
private def q19xRead27 : Source := ((Grid.aux18432.th.append 256 Grid.aux36864.th).append 512 (Grid.aux49152.th.append 256 Grid.aux24576.th))
private theorem q19xRead27Ok : q19xRead27.Valid 1024 Sample.th := ((Grid.certified18432.th.append Grid.certified36864.th).append (Grid.certified49152.th.append Grid.certified24576.th))
private def q19xRead28 : Source := (q19xRead27.block 20 0x204020402040204020401050306010503060105030601050306020c000600060006000601090006)
private theorem q19xRead28Ok : q19xRead28.Valid 20 Sample.th := (q19xRead27Ok.block (m:=20) (code:=0x204020402040204020401050306010503060105030601050306020c000600060006000601090006) (by decide +kernel))
private def q19xRead29 : Source := (((Grid.aux63232.th.append 256 Grid.aux62208.th).append 512 (Grid.aux69376.th.append 256 Grid.aux73728.th)).append 1024 ((Grid.aux75520.th.append 256 Grid.aux81664.th).append 512 Grid.aux87808.th))
private theorem q19xRead29Ok : q19xRead29.Valid 1792 Sample.th := (((Grid.certified63232.th.append Grid.certified62208.th).append (Grid.certified69376.th.append Grid.certified73728.th)).append ((Grid.certified75520.th.append Grid.certified81664.th).append Grid.certified87808.th))
private def q19xRead30 : Source := (q19xRead29.block 20 0x6140514041402140014061406140514051404140414021402140014031303130313021401d60014)
private theorem q19xRead30Ok : q19xRead30.Valid 20 Sample.th := (q19xRead29Ok.block (m:=20) (code:=0x6140514041402140014061406140514051404140414021402140014031303130313021401d60014) (by decide +kernel))
private def q19xRead31 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q19xRead31Ok : q19xRead31.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q19xRead32 : Source := (q19xRead31.block 20 0x8000600040002000000080008000600060004000400020002000000080006000400020000000000)
private theorem q19xRead32Ok : q19xRead32.Valid 20 Sample.v := (q19xRead31Ok.block (m:=20) (code:=0x8000600040002000000080008000600060004000400020002000000080006000400020000000000) (by decide +kernel))
private def q19xRead33 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q19xRead33Ok : q19xRead33.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q19xRead34 : Source := (q19xRead33.block 20 0x8000600040002000000080008000600060004000400020002000000080006000400020000000000)
private theorem q19xRead34Ok : q19xRead34.Valid 20 Sample.U := (q19xRead33Ok.block (m:=20) (code:=0x8000600040002000000080008000600060004000400020002000000080006000400020000000000) (by decide +kernel))
private def q19xRead35 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q19xRead35Ok : q19xRead35.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q19xRead36 : Source := (q19xRead35.block 20 0x8010601040102010001080108010601060104010401020102010001080106010401020100010001)
private theorem q19xRead36Ok : q19xRead36.Valid 20 Sample.U := (q19xRead35Ok.block (m:=20) (code:=0x8010601040102010001080108010601060104010401020102010001080106010401020100010001) (by decide +kernel))
private def q19xRead37 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q19xRead37Ok : q19xRead37.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q19xRead38 : Source := (q19xRead37.block 20 0x8000600040002000000080008000600060004000400020002000000080006000400020000000000)
private theorem q19xRead38Ok : q19xRead38.Valid 20 Sample.U := (q19xRead37Ok.block (m:=20) (code:=0x8000600040002000000080008000600060004000400020002000000080006000400020000000000) (by decide +kernel))
private def q19xRead39 : Source := (q19xRead37.block 20 0x8010601040102010001080108010601060104010401020102010001080106010401020100010001)
private theorem q19xRead39Ok : q19xRead39.Valid 20 Sample.U := (q19xRead37Ok.block (m:=20) (code:=0x8010601040102010001080108010601060104010401020102010001080106010401020100010001) (by decide +kernel))
private def q19xRead40 : Source := (Grid.page1536.discount.append 512 Grid.page1024.discount)
private theorem q19xRead40Ok : q19xRead40.Valid 1024 Sample.v := (Grid.verified1536.1.append Grid.verified1024.1)
private def q19xRead41 : Source := (q19xRead40.block 20 0xba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba030600ba00ba00ba00ba027000ba)
private theorem q19xRead41Ok : q19xRead41.Valid 20 Sample.v := (q19xRead40Ok.block (m:=20) (code:=0xba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba030600ba00ba00ba00ba027000ba) (by decide +kernel))
private def q19xRead42 : Source := (Grid.page0.discount.pull 20 0x40201008058201008040201008040441008040201a08)
private theorem q19xRead42Ok : q19xRead42.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x40201008058201008040201008040441008040201a08)
def q19xInput : Cubes := ⟨⟨⟨packedWord(20,43,288248518093570048,0xc000000000120000000001800000000018000000000000000000018000000000300000000004800000000090000000000c000000000180000000001800000000030000000000000000000030000000000480000000006000000000060000000000000000000000000000000),true⟩,⟨packedWord(20,43,288250167361011712,0xc000000000120000000001800000000018000000000000000000018000000000300000000004800000000090000000000c000000000180000000001800000000030000000000000000000030000000000480000000006000000000060000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(20,32,288230378350734999,0x83126e98000000000000000000000000000000004189374c00000000),true⟩,⟨packedWord(20,32,288230380549758255,0x83126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e9883126e980000000083126e98),true⟩⟩,⟨⟨packedWord(20,52,290705170667405312,0xea5b000000000ea5b000000000ea5b000000000ea5b000000000ea5b0000000008c9d0000000002edf0000000008c9d0000000002edf0000000008c9d0000000002edf0000000008c9d0000000002edf0000000002edf00000000000000000000000000000000000000000000000000000000000002edf0000000000000000000000),true⟩,⟨packedWord(20,54,291529735668760576,0x8c9d000000000232740000000008c9d000000000232740000000008c9d0000000000bb7c000000000176f8000000000bb7c000000000176f8000000000bb7c000000000176f8000000000bb7c000000000176f8000000000bb7c0000000000000000000000000000000000000000000000000000000000000002edf00000000000000000000000),true⟩⟩,⟨⟨packedWord(20,0,288231475663339520,0x0),true⟩,⟨packedWord(20,0,288256764430778368,0x0),true⟩⟩⟩
def q19xLeaf : LeafData := ⟨⟨⟨q19xRead2,q19xRead4⟩,⟨⟨packedWord(20,31,288230377225453568,0x1000000000000000000000000000000000000001000000000000000),true⟩,⟨q19xRead5,q19xRead6⟩⟩,⟨⟨packedWord(20,38,288233188549984256,0xcf80000000000000000),true⟩,⟨q19xRead7,q19xRead8⟩⟩,⟨packedWord(20,47,288413628089664855,0x29aaaaaaca06800000000000),packedWord(20,48,288505254058662245,0xfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201ac000000000000fa00000201acfa00000201acfa00000201acfa00000201ac53555555ca4dfa00000201ac)⟩,⟨q19xRead10,q19xRead12⟩,⟨⟨q19xRead14,⟨q19xRead16,q19xRead17⟩⟩,⟨q19xRead19,⟨q19xRead21,q19xRead22⟩⟩⟩,⟨q19xRead24,q19xRead26⟩,⟨q19xRead28,q19xRead30⟩,⟨⟨packedWord(20,23,288231475663339520,0x52000d0c020c5852478ce945a000000000000000020000000000a4000000003430000059ed0a400000000000000000000000020da800002),packedWord(20,38,288231475800273831,0x8c3b41151230ed045448c3b41151230ed045448c3b41151230ed045448c3b41151230ed045448c3b41151230ed045448c3b41151230ed045448c3b41151230ed04544000000000009c2a4c99360950424a30ed04544596011ea9a30ed04544)⟩,⟨packedWord(20,47,288321033472772451,0x5285c2bc017ca50b857802f94a170af005f2942e15e00be5285c2bc017ca50b857802f94a170af005f2942e15e00be5285c2bc017ca50b857802f94a170af005f2942e15e00be5285c2bc017ca50b857802f8000000000004c46ab2b71856b6565641f66a50b857802fb829ad63b56aa942e15e00be),packedWord(20,48,288504572352270143,0xfa9def5a65c9fa9b31b22c7dfa8ee971e6defa57e550e3bff961e91d7a3dfa9eaed8c175fa9eb8622942fa9e8be74e3dfa9eb6a3d774fa9def4b2395fa9eaed8c175fa9b31752459fa9e8be37dad00000000000000bcc2ef01c4fa9eb8622942fa9eb6a3d774fa9eaed8c17553e98089f315fa9e8be37dad)⟩,⟨packedWord(20,28,288230376254267897,0x75b4ec0fe8f9919fa5fb26007e34cf1643872dea94cf1643872dea94cf1643872dea94cf1643872dea9adcf1c0fba1ff7fba1ff7fba1ff7fba1ff76c9d3a9fba1ff7),packedWord(20,29,288230376334948413,0xe8f21995d613683a3c86657584da0e8f21995d613683a3c86657584da2bac26d2463c21b231e10d918f086c8c784355d61369231e10d)⟩,⟨packedWord(20,40,288230376151711744,0xffc28208ff00000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(20,44,288250094805566260,0xbf46b4bf4eeae3eeec13439c8fdeae4d58a24a447eb276e3a1b149f7e1cc16b2189620ae88e8a7e1cc16b2189620ae88e8a7e1cc16b2189620ae88e8a7e1cc16b2189620ae88e8a000000000007999e4d17bb7999e4d17bb7999e4d17bb7999e4d17bb5d15c5d76707999e4d17bb),true⟩⟩⟩,⟨⟨q19xRead32,none⟩,⟨⟨q19xRead34,q19xRead36⟩,⟨q19xRead38,q19xRead39⟩,q19xRead41,q19xRead42,⟨packedWord(20,15,288231475663339561,0x24418c0e6f82800000000009101220c6018c0e6f1cdf05000000091063039be0a04140),packedWord(20,17,288231475663339708,0xa1c1bbc40af923700000000002870143837781bbc40af2057c91b80000028706ef102be48dd246e)⟩,⟨packedWord(20,24,288233595896593250,0xab4639a972d7a1d345823791000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000ab4639a972d7a1d345823791000000000000),packedWord(20,24,288233595898478960,0xab4647a972e4a1d35182379b000000ab4647ab4647a972e4a972e4a1d351a1d35182379b82379b000000ab4647a972e4a1d35182379b000000000000)⟩,⟨packedWord(20,22,288233595905127318,0xa5fba290ed39ced81f9bc500000297ee8a5fba290ed3a43b4e73b609ced81f9bc57e6f1400000a5fba290ed39ced81f9bc500000000000),packedWord(20,22,288233595907013038,0xa5fbae90ed69ced8df9bc800000297eeba5fbae90ed6a43b5a73b639ced8df9bc87e6f2000000a5fbae90ed69ced8df9bc800000000000)⟩⟩,⟨⟨packedWord(20,28,288230376254267897,0x75b4ec0fe8f9919fa5fb26007e34cf1643872dea94cf1643872dea94cf1643872dea94cf1643872dea9adcf1c0fba1ff7fba1ff7fba1ff7fba1ff76c9d3a9fba1ff7),packedWord(20,29,288230376334948413,0xe8f21995d613683a3c86657584da0e8f21995d613683a3c86657584da2bac26d2463c21b231e10d918f086c8c784355d61369231e10d),packedWord(20,29,288230376283219930,0x178eaec18b7d3e137fd450db5c889292a60d344e5a44a4a9834d139691292a60d344e5a44a4a9834d139692d0efb0223d86b511ec35a88f61ad447b0d690c3a41111ec35a),packedWord(20,29,288230376283219931,0x178eaec18b7d3e137fd450db5c889292a60d344e5a44a4a9834d139691292a60d344e5a44a4a9834d139692d0efb0223d86b511ec35a88f61ad447b0d690c3a41111ec35a)⟩,⟨packedWord(20,35,288230425144886764,0x344a76ea4e14d07462dc68d7c1853455114000000000000000000d129dba91a253b75270a683a30e14d07462dc68d7c15b8d1af830a68aa229081ce157a1039c2af42073855eb71a35f062daf7b49c29a2a88a),packedWord(20,37,288230460710015813,0x633e39800319f1cc0018cf8e6000c67c73000633e3997a2da58321c06cae065e8b6960c8701b2b8197a2da58321c06cae065e8b6960c8701b2b8180000000035b01930c5ad80c9862d6c064c316b60326188bd01dbeb1ad80c9862),packedWord(20,35,288230438195405901,0x28db2a128aafaf6d9219ce6b145e336c2ec557b7d5ccc69a1525219c5a83c31a685494bc646d118c69a15253e088bf6cc2944b3cabc537e4a3e7923037fcf24606ff9e48c0dff3c9181bd3b2400717cf24606f),packedWord(20,35,288230438195405902,0x28db2a128aafaf6d9219ce6b145e336c2ec557b7d5ccc69a1525219c5a83c31a685494bc646d118c69a15253e088bf6cc2944b3cabc537e4a3e7923037fcf24606ff9e48c0dff3c9181bd3b2400717cf24606f)⟩,⟨packedWord(20,19,288231475662889226,0xdb529b2dab43b05567a00001b6a536d4a6cb6ad96d5a1d8343b05567aaacf4000036d4a6cb6ad0ec1559e8000000000),packedWord(20,17,288231475663239051,0xc3c06106ae9e130e6000061e030f01841ac20d5d3c2e9e130e69873000030f01841aba784c39800000000),packedWord(20,18,288231475663126820,0xcf34b35a6c56128578000033cd2cf34b35a6cd69b1584c56128578a15e00000cf34b35a6c56128578000000000),packedWord(20,18,288231475663126821,0xcf34b35a6c56128578000033cd2cf34b35a6cd69b1584c56128578a15e00000cf34b35a6c56128578000000000)⟩,⟨packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0)⟩,⟨packedWord(20,30,288231475084186209,0x899a58ea20649fd81dd8f55a10e60a000000022740e7289e1583a238d134892f9de612f062b86123031c880c68781cf6851416cd189f276aa25efdc287684899f8673572f37f37d5198d6c),packedWord(20,27,288231475562870330,0xbf291877b0082ed86266ca6f9c400000017e8e3eafd9498df043cbbe90b1970f54deeb72d24fc79c9aa3f40ebf96ce6fdd0a65f6a66cbc0dbb95f2e8f17f2d9cbbdf4d3),packedWord(20,28,288231475420178491,0xe6d2b90e4e7460db17d58b150cf80000000e745fc8e76fbb2e5edb59e67d9e2df1046be196358c04a3b8cb9a88373ed4c1e795b8de6e98c9e37aa92d416cc45f522e58f21d63),packedWord(20,28,288231475420178492,0xe6d2b90e4e7460db17d58b150cf80000000e745fc8e76fbb2e5edb59e67d9e2df1046be196358c04a3b8cb9a88373ed4c1e795b8de6e98c9e37aa92d416cc45f522e58f21d63)⟩⟩,⟨packedWord(20,24,288233595896593250,0xab4639a972d7a1d345823791000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791000000ab4639a972d7a1d345823791000000000000),packedWord(20,22,288233595907013038,0xa5fbae90ed69ced8df9bc800000297eeba5fbae90ed6a43b5a73b639ced8df9bc87e6f2000000a5fbae90ed69ced8df9bc800000000000),packedWord(20,23,288233595903250502,0xa8c1154def067dfcec0364700000151822aa3045537bc1a6f7833efe767dfcec03647806c8e000002a3045537bc19f7f3b00d91c00000000000),packedWord(20,23,288233595903250503,0xa8c1154def067dfcec0364700000151822aa3045537bc1a6f7833efe767dfcec03647806c8e000002a3045537bc19f7f3b00d91c00000000000)⟩,⟨packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0)⟩,⟨⟨packedWord(20,47,288413628089664855,0x29aaaaaaca06800000000000),packedWord(20,48,288505254058662245,0xfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201ac000000000000fa00000201acfa00000201acfa00000201acfa00000201ac53555555ca4dfa00000201ac),packedWord(20,47,288450278477262144,0x640000005848c8000000b09190000001612320000002c24640000005848c8000000b09190000001612320000002c24640000005848c8000000b09190000001612320000002c2464000000584800000000000190000001612320000002c24640000005848c8000000b092adb6db7073e320000002c24),packedWord(20,47,288450278477262145,0x640000005848c8000000b09190000001612320000002c24640000005848c8000000b09190000001612320000002c24640000005848c8000000b09190000001612320000002c2464000000584800000000000190000001612320000002c24640000005848c8000000b092adb6db7073e320000002c24)⟩,⟨packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0)⟩,packedWord(20,0,288230376151711744,0x0),packedWord(20,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q19xLeafValid : q19xLeaf.Valid 20 := ⟨⟨⟨q19xRead2Ok,q19xRead4Ok⟩,⟨q19xRead5Ok,q19xRead6Ok⟩,⟨q19xRead7Ok,q19xRead8Ok⟩,⟨q19xRead10Ok,q19xRead12Ok⟩,⟨⟨q19xRead14Ok,⟨q19xRead16Ok,q19xRead17Ok⟩⟩,⟨q19xRead19Ok,⟨q19xRead21Ok,q19xRead22Ok⟩⟩⟩,⟨q19xRead24Ok,q19xRead26Ok⟩,⟨q19xRead28Ok,q19xRead30Ok⟩⟩,⟨⟨q19xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q19xRead34Ok,q19xRead36Ok⟩,⟨q19xRead38Ok,q19xRead39Ok⟩,q19xRead41Ok,q19xRead42Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q19xCheck : Safe.Wide.direct q19xLeaf 20 pMiddleZero .post q19xInput = true := by decide +kernel
theorem q19xDone  : Solved pMiddleZero .post 1 20 q19xInput := Safe.Wide.direct_correct q19xLeafValid q19xCheck
end FreeOrder.FullInfo.Packed.GenZeroPost
