import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.HighGrid.Tile55296
import FreeOrder.FullInfo.HighGrid.Tile62464
import FreeOrder.FullInfo.HighGrid.Tile62976
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile75264
import FreeOrder.FullInfo.HighGrid.Tile81408
import FreeOrder.FullInfo.HighGrid.Tile87552
import FreeOrder.FullInfo.HighGrid.Tile93696
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page23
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
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q95xRead1 : Source := (((Grid.page61440.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 (Grid.page92160.discount.append 512 Grid.page67584.discount))
private theorem q95xRead1Ok : q95xRead1.Valid 3072 Sample.v := (((Grid.verified61440.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append (Grid.verified92160.1.append Grid.verified67584.1))
private def q95xRead2 : Source := (q95xRead1.block 16 0x8000600040002000a000a000800080006000600040004000200020000000000)
private theorem q95xRead2Ok : q95xRead2.Valid 16 Sample.v := (q95xRead1Ok.block (m:=16) (code:=0x8000600040002000a000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q95xRead3 : Source := (((Grid.page67584.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 (Grid.page98304.discount.append 512 Grid.page73728.discount))
private theorem q95xRead3Ok : q95xRead3.Valid 3072 Sample.v := (((Grid.verified67584.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append (Grid.verified98304.1.append Grid.verified73728.1))
private def q95xRead4 : Source := (q95xRead3.block 16 0x8000600040002000a000a000800080006000600040004000200020000000000)
private theorem q95xRead4Ok : q95xRead4.Valid 16 Sample.v := (q95xRead3Ok.block (m:=16) (code:=0x8000600040002000a000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q95xRead5 : Source := (Grid.page0.discount.pull 16 0x5aad56ab55aad59ab566ad59ab566ad59ab5)
private theorem q95xRead5Ok : q95xRead5.Valid 16 Sample.v :=
  (Grid.verified0.1.pullFull 16 0x5aad56ab55aad59ab566ad59ab566ad59ab5)
private def q95xRead6 : Source := (Grid.page0.discount.pull 16 0x5b2d96cb65b2d99cb6672d99cb6672d99cb6)
private theorem q95xRead6Ok : q95xRead6.Valid 16 Sample.v :=
  (Grid.verified0.1.pullFull 16 0x5b2d96cb65b2d99cb6672d99cb6672d99cb6)
private def q95xRead7 : Source := (Grid.page4608.discount.append 512 Grid.page4096.discount)
private theorem q95xRead7Ok : q95xRead7.Valid 1024 Sample.v := (Grid.verified4608.1.append Grid.verified4096.1)
private def q95xRead8 : Source := (q95xRead7.block 16 0x3f403f403f403f403f403f403f400c903f400c903f400c903f400c903f400c9)
private theorem q95xRead8Ok : q95xRead8.Valid 16 Sample.v := (q95xRead7Ok.block (m:=16) (code:=0x3f403f403f403f403f403f403f400c903f400c903f400c903f400c903f400c9) (by decide +kernel))
private def q95xRead9 : Source := (q95xRead7.block 16 0x3f503f503f503f503f503f503f500ca03f500ca03f500ca03f500ca03f500ca)
private theorem q95xRead9Ok : q95xRead9.Valid 16 Sample.v := (q95xRead7Ok.block (m:=16) (code:=0x3f503f503f503f503f503f503f500ca03f500ca03f500ca03f500ca03f500ca) (by decide +kernel))
private def q95xRead10 : Source := (((Grid.page0.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page4096.discount)).append 2048 (Grid.page17920.discount.append 512 Grid.page10240.discount))
private theorem q95xRead10Ok : q95xRead10.Valid 3072 Sample.v := (((Grid.verified0.1.append Grid.verified5632.1).append (Grid.verified11776.1.append Grid.verified4096.1)).append (Grid.verified17920.1.append Grid.verified10240.1))
private def q95xRead11 : Source := (q95xRead10.block 16 0xa5409fe065405fe000003fe0000000000000000)
private theorem q95xRead11Ok : q95xRead11.Valid 16 Sample.v := (q95xRead10Ok.block (m:=16) (code:=0xa5409fe065405fe000003fe0000000000000000) (by decide +kernel))
private def q95xRead12 : Source := ((((Grid.page17920.discount.append 512 Grid.page11776.discount).append 1024 (Grid.page30208.discount.append 512 Grid.page24064.discount)).append 2048 ((Grid.page36352.discount.append 512 Grid.page42496.discount).append 1024 (Grid.page48640.discount.append 512 Grid.page7680.discount))).append 4096 ((Grid.page13824.discount.append 512 Grid.page19968.discount).append 1024 (Grid.page26112.discount.append 512 Grid.page32256.discount)))
private theorem q95xRead12Ok : q95xRead12.Valid 6144 Sample.v := ((((Grid.verified17920.1.append Grid.verified11776.1).append (Grid.verified30208.1.append Grid.verified24064.1)).append ((Grid.verified36352.1.append Grid.verified42496.1).append (Grid.verified48640.1.append Grid.verified7680.1))).append ((Grid.verified13824.1.append Grid.verified19968.1).append (Grid.verified26112.1.append Grid.verified32256.1)))
private def q95xRead13 : Source := (q95xRead12.block 16 0x17a915a913a911a90fa907670b9d0d67099d0b67059d0967079d0567039d0167)
private theorem q95xRead13Ok : q95xRead13.Valid 16 Sample.v := (q95xRead12Ok.block (m:=16) (code:=0x17a915a913a911a90fa907670b9d0d67099d0b67059d0967079d0567039d0167) (by decide +kernel))
private def q95xRead14 : Source := ((Grid.aux49152.phi.append 256 Grid.aux55296.phi).append 512 Grid.aux65536.phi)
private theorem q95xRead14Ok : q95xRead14.Valid 768 Sample.phi := ((Grid.certified49152.phi.append Grid.certified55296.phi).append Grid.certified65536.phi)
private def q95xRead15 : Source := (q95xRead14.block 16 0x256025602560256025600980162009801620098016200980162009801620098)
private theorem q95xRead15Ok : q95xRead15.Valid 16 Sample.phi := (q95xRead14Ok.block (m:=16) (code:=0x256025602560256025600980162009801620098016200980162009801620098) (by decide +kernel))
private def q95xRead16 : Source := ((Grid.aux49152.dphi.append 256 Grid.aux55296.dphi).append 512 Grid.aux65536.dphi)
private theorem q95xRead16Ok : q95xRead16.Valid 768 Sample.dphi := ((Grid.certified49152.dphi.append Grid.certified55296.dphi).append Grid.certified65536.dphi)
private def q95xRead17 : Source := (q95xRead16.block 16 0x256025602560256025600980162009801620098016200980162009801620098)
private theorem q95xRead17Ok : q95xRead17.Valid 16 Sample.dphi := (q95xRead16Ok.block (m:=16) (code:=0x256025602560256025600980162009801620098016200980162009801620098) (by decide +kernel))
private def q95xRead18 : Source := (q95xRead16.block 16 0x257025702570257025700990163009901630099016300990163009901630099)
private theorem q95xRead18Ok : q95xRead18.Valid 16 Sample.dphi := (q95xRead16Ok.block (m:=16) (code:=0x257025702570257025700990163009901630099016300990163009901630099) (by decide +kernel))
private def q95xRead19 : Source := ((((Grid.aux62720.phi.append 256 Grid.aux62976.phi).append 512 (Grid.aux73728.phi.append 256 Grid.aux75264.phi)).append 1024 ((Grid.aux81408.phi.append 256 Grid.aux81664.phi).append 512 (Grid.aux69120.phi.append 256 Grid.aux87552.phi))).append 2048 Grid.aux93696.phi)
private theorem q95xRead19Ok : q95xRead19.Valid 2304 Sample.phi := ((((Grid.certified62720.phi.append Grid.certified62976.phi).append (Grid.certified73728.phi.append Grid.certified75264.phi)).append ((Grid.certified81408.phi.append Grid.certified81664.phi).append (Grid.certified69120.phi.append Grid.certified87552.phi))).append Grid.certified93696.phi)
private def q95xRead20 : Source := (q95xRead19.block 16 0x80c070c040c030c060c060c05ab020105ab0201040c0201030c0201010c0037)
private theorem q95xRead20Ok : q95xRead20.Valid 16 Sample.phi := (q95xRead19Ok.block (m:=16) (code:=0x80c070c040c030c060c060c05ab020105ab0201040c0201030c0201010c0037) (by decide +kernel))
private def q95xRead21 : Source := ((((Grid.aux62720.dphi.append 256 Grid.aux62976.dphi).append 512 (Grid.aux73728.dphi.append 256 Grid.aux75264.dphi)).append 1024 ((Grid.aux81408.dphi.append 256 Grid.aux81664.dphi).append 512 (Grid.aux69120.dphi.append 256 Grid.aux87552.dphi))).append 2048 Grid.aux93696.dphi)
private theorem q95xRead21Ok : q95xRead21.Valid 2304 Sample.dphi := ((((Grid.certified62720.dphi.append Grid.certified62976.dphi).append (Grid.certified73728.dphi.append Grid.certified75264.dphi)).append ((Grid.certified81408.dphi.append Grid.certified81664.dphi).append (Grid.certified69120.dphi.append Grid.certified87552.dphi))).append Grid.certified93696.dphi)
private def q95xRead22 : Source := (q95xRead21.block 16 0x80c070c040c030c060c060c05ab020105ab0201040c0201030c0201010c0037)
private theorem q95xRead22Ok : q95xRead22.Valid 16 Sample.dphi := (q95xRead21Ok.block (m:=16) (code:=0x80c070c040c030c060c060c05ab020105ab0201040c0201030c0201010c0037) (by decide +kernel))
private def q95xRead23 : Source := (q95xRead21.block 16 0x80d070d040d030d060d060d05ac020205ac0202040d0202030d0202010d0038)
private theorem q95xRead23Ok : q95xRead23.Valid 16 Sample.dphi := (q95xRead21Ok.block (m:=16) (code:=0x80d070d040d030d060d060d05ac020205ac0202040d0202030d0202010d0038) (by decide +kernel))
private def q95xRead24 : Source := ((Grid.aux49152.sinc.append 256 Grid.aux55296.sinc).append 512 Grid.aux65536.sinc)
private theorem q95xRead24Ok : q95xRead24.Valid 768 Sample.sinc := ((Grid.certified49152.sinc.append Grid.certified55296.sinc).append Grid.certified65536.sinc)
private def q95xRead25 : Source := (q95xRead24.block 16 0x256025602560256025600980162009801620098016200980162009801620098)
private theorem q95xRead25Ok : q95xRead25.Valid 16 Sample.sinc := (q95xRead24Ok.block (m:=16) (code:=0x256025602560256025600980162009801620098016200980162009801620098) (by decide +kernel))
private def q95xRead26 : Source := ((((Grid.aux62720.sinc.append 256 Grid.aux62976.sinc).append 512 (Grid.aux73728.sinc.append 256 Grid.aux75264.sinc)).append 1024 ((Grid.aux81408.sinc.append 256 Grid.aux81664.sinc).append 512 (Grid.aux69120.sinc.append 256 Grid.aux87552.sinc))).append 2048 Grid.aux93696.sinc)
private theorem q95xRead26Ok : q95xRead26.Valid 2304 Sample.sinc := ((((Grid.certified62720.sinc.append Grid.certified62976.sinc).append (Grid.certified73728.sinc.append Grid.certified75264.sinc)).append ((Grid.certified81408.sinc.append Grid.certified81664.sinc).append (Grid.certified69120.sinc.append Grid.certified87552.sinc))).append Grid.certified93696.sinc)
private def q95xRead27 : Source := (q95xRead26.block 16 0x80d070d040d030d060d060d05ac020205ac0202040d0202030d0202010d0038)
private theorem q95xRead27Ok : q95xRead27.Valid 16 Sample.sinc := (q95xRead26Ok.block (m:=16) (code:=0x80d070d040d030d060d060d05ac020205ac0202040d0202030d0202010d0038) (by decide +kernel))
private def q95xRead28 : Source := ((Grid.aux49152.th.append 256 Grid.aux55296.th).append 512 Grid.aux65536.th)
private theorem q95xRead28Ok : q95xRead28.Valid 768 Sample.th := ((Grid.certified49152.th.append Grid.certified55296.th).append Grid.certified65536.th)
private def q95xRead29 : Source := (q95xRead28.block 16 0x256025602560256025600980162009801620098016200980162009801620098)
private theorem q95xRead29Ok : q95xRead29.Valid 16 Sample.th := (q95xRead28Ok.block (m:=16) (code:=0x256025602560256025600980162009801620098016200980162009801620098) (by decide +kernel))
private def q95xRead30 : Source := ((((Grid.aux62720.th.append 256 Grid.aux62976.th).append 512 (Grid.aux73728.th.append 256 Grid.aux75264.th)).append 1024 ((Grid.aux81408.th.append 256 Grid.aux81664.th).append 512 (Grid.aux69120.th.append 256 Grid.aux87552.th))).append 2048 Grid.aux93696.th)
private theorem q95xRead30Ok : q95xRead30.Valid 2304 Sample.th := ((((Grid.certified62720.th.append Grid.certified62976.th).append (Grid.certified73728.th.append Grid.certified75264.th)).append ((Grid.certified81408.th.append Grid.certified81664.th).append (Grid.certified69120.th.append Grid.certified87552.th))).append Grid.certified93696.th)
private def q95xRead31 : Source := (q95xRead30.block 16 0x80d070d040d030d060d060d05ac020205ac0202040d0202030d0202010d0038)
private theorem q95xRead31Ok : q95xRead31.Valid 16 Sample.th := (q95xRead30Ok.block (m:=16) (code:=0x80d070d040d030d060d060d05ac020205ac0202040d0202030d0202010d0038) (by decide +kernel))
private def q95xRead32 : Source := (((Grid.page64512.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 (Grid.page95232.discount.append 512 Grid.page70656.discount))
private theorem q95xRead32Ok : q95xRead32.Valid 3072 Sample.v := (((Grid.verified64512.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append (Grid.verified95232.1.append Grid.verified70656.1))
private def q95xRead33 : Source := (q95xRead32.block 16 0x8000600040002000a000a000800080006000600040004000200020000000000)
private theorem q95xRead33Ok : q95xRead33.Valid 16 Sample.v := (q95xRead32Ok.block (m:=16) (code:=0x8000600040002000a000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q95xRead34 : Source := (((Grid.page61440.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 (Grid.page92160.price.append 512 Grid.page67584.price))
private theorem q95xRead34Ok : q95xRead34.Valid 3072 Sample.U := (((Grid.verified61440.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append (Grid.verified92160.2.append Grid.verified67584.2))
private def q95xRead35 : Source := (q95xRead34.block 16 0x8000600040002000a000a000800080006000600040004000200020000000000)
private theorem q95xRead35Ok : q95xRead35.Valid 16 Sample.U := (q95xRead34Ok.block (m:=16) (code:=0x8000600040002000a000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q95xRead36 : Source := (((Grid.page67584.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 (Grid.page98304.price.append 512 Grid.page73728.price))
private theorem q95xRead36Ok : q95xRead36.Valid 3072 Sample.U := (((Grid.verified67584.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append (Grid.verified98304.2.append Grid.verified73728.2))
private def q95xRead37 : Source := (q95xRead36.block 16 0x8010601040102010a010a010801080106010601040104010201020100010001)
private theorem q95xRead37Ok : q95xRead37.Valid 16 Sample.U := (q95xRead36Ok.block (m:=16) (code:=0x8010601040102010a010a010801080106010601040104010201020100010001) (by decide +kernel))
private def q95xRead38 : Source := (((Grid.page64512.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 (Grid.page95232.price.append 512 Grid.page70656.price))
private theorem q95xRead38Ok : q95xRead38.Valid 3072 Sample.U := (((Grid.verified64512.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append (Grid.verified95232.2.append Grid.verified70656.2))
private def q95xRead39 : Source := (q95xRead38.block 16 0x8000600040002000a000a000800080006000600040004000200020000000000)
private theorem q95xRead39Ok : q95xRead39.Valid 16 Sample.U := (q95xRead38Ok.block (m:=16) (code:=0x8000600040002000a000a000800080006000600040004000200020000000000) (by decide +kernel))
private def q95xRead40 : Source := (q95xRead38.block 16 0x8010601040102010a010a010801080106010601040104010201020100010001)
private theorem q95xRead40Ok : q95xRead40.Valid 16 Sample.U := (q95xRead38Ok.block (m:=16) (code:=0x8010601040102010a010a010801080106010601040104010201020100010001) (by decide +kernel))
private def q95xRead41 : Source := ((Grid.page4096.discount.append 512 Grid.page4608.discount).append 1024 Grid.page5120.discount)
private theorem q95xRead41Ok : q95xRead41.Valid 1536 Sample.v := ((Grid.verified4096.1.append Grid.verified4608.1).append Grid.verified5120.1)
private def q95xRead42 : Source := (q95xRead41.block 16 0x409035c02a801ed012a03550239016b0239016b0239016b0239016b00d10107)
private theorem q95xRead42Ok : q95xRead42.Valid 16 Sample.v := (q95xRead41Ok.block (m:=16) (code:=0x409035c02a801ed012a03550239016b0239016b0239016b0239016b00d10107) (by decide +kernel))
private def q95xRead43 : Source := (((Grid.page0.discount.pull 11 0x5f3577cd5df3577cd5df3577c).append 11 (Grid.page512.discount.slice 148 1)).append 12 (Grid.page0.discount.pull 4 0xbe5f2f97c))
private theorem q95xRead43Ok : q95xRead43.Valid 16 Sample.v :=
  (((Grid.verified0.1.pullFull 11 0x5f3577cd5df3577cd5df3577c).append (Grid.verified512.1.slice (i:=148) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 4 0xbe5f2f97c))
def q95xInput : Cubes := ⟨⟨⟨packedWord(16,43,288246868826128384,0xf0000000001800000000024000000000300000000003000000000060000000003c00000000078000000000c00000000018000000000240000000004800000000060000000000c0000000000000000000000000000000),true⟩,⟨packedWord(16,43,288248518093570048,0xf0000000001800000000024000000000300000000003000000000060000000003c00000000078000000000c00000000018000000000240000000004800000000060000000000c0000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(16,34,288230469610200104,0xac083127000000000ac083127000000000ac083127000000000ac083127000000000ac083127000000000),true⟩,⟨packedWord(16,34,288230481155072196,0xac0831276b020c49dac0831276b020c49dac0831276b020c49dac083127400000000ac083127400000000ac083127400000000ac083127400000000ac083127400000000),true⟩⟩,⟨⟨packedWord(16,46,288386081601093632,0xbb7c00000002edf00000000bb7c00000002edf00000000bb7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(16,48,288437616913678336,0xbb7c00000000bb7c00000000bb7c00000000bb7c00000000bb7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(16,0,288231475663339520,0x0),true⟩,⟨packedWord(16,0,288256764430778368,0x0),true⟩⟩⟩
def q95xLeaf : LeafData := ⟨⟨⟨q95xRead2,q95xRead4⟩,⟨⟨packedWord(16,33,288230424738529280,0x30000000000000000c00000000000000030000000000000000c00000000000000030000000000000000),true⟩,⟨q95xRead5,q95xRead6⟩⟩,⟨⟨packedWord(16,36,288231609881067520,0xd50000000000000000d50000000000000000d50000000000000000d50000000000000000d50000000),true⟩,⟨q95xRead8,q95xRead9⟩⟩,⟨packedWord(16,41,288240748902917111,0x10988afcf90000000000042622bf3e4000000000010988afcf90000000000042622bf3e4000000000010988afcf90),packedWord(16,41,288241889362473864,0xa59176a860d2c8bb543069645daa1834b22ed50c1a59176a860d2c8bb5430400000000014b22ed50c1000000000052c8bb5430400000000014b22ed50c1000000000052c8bb5430400000000014b22ed50c1)⟩,⟨q95xRead11,q95xRead13⟩,⟨⟨q95xRead15,⟨q95xRead17,q95xRead18⟩⟩,⟨q95xRead20,⟨q95xRead22,q95xRead23⟩⟩⟩,⟨q95xRead25,q95xRead27⟩,⟨q95xRead29,q95xRead31⟩,⟨⟨packedWord(16,15,288231475663339520,0x1b5002c89460e040004674000000000000000),packedWord(16,38,288231475663339520,0x6a9db772000817cc0198d1d3c56c0a2ef75630000000000d6bab1adf00000000000000000000000000000000000000)⟩,⟨packedWord(16,42,288235126780061137,0x195d23db05065748f6c14195d23db05065748f6c14195d23db05065748f6c1409742e51facf8e2990beea74fada7774c6329b5a41195d23db0500000000000195d23db050ea38e753d7195d23db050ea38e753d7),packedWord(16,43,288236267683309958,0xcce020ddf7198dabd648d729b997fd5360debecab249f48d0391339813b10ce7400000000000a788a88f70a391ee5b9c629a72736cc28db0ceb0418942a0f15d4a2c3849ecaf9993b38aa164d69228ceee45b5462dc3)⟩,⟨packedWord(16,32,288230380236805528,0x1115afe924bf74ca3b9eef20568f3483683597a1683597a1683597a1683597a1683597a1683597a1683597a1683597a1683597a1a380430477fb7cf3),packedWord(16,31,288230381985148218,0x1cc53803798a7006f314e00de629c01bcc53803798a7006f314e00de629c01bcc53803798a7006f314e00d)⟩,⟨packedWord(16,40,288230376151711744,0xf4429cf5cff4e4beeb7f0000000000f52ec159c60000000000fb3717540f0000000000000000000000000000000000000000),true⟩,⟨packedWord(16,40,288234170132308814,0xa5ee76117882f32fac7b5eb7d2ce21391761607611e52336cd81a7d5a9e0485aa2c57281a7d5a9e0485aa2c57281a7d5a9e0485aa2c57281a7d5a9e0485aa2c57281a7d5a9e000000000006b6e8e7b7d),true⟩⟩⟩,⟨⟨q95xRead33,none⟩,⟨⟨q95xRead35,q95xRead37⟩,⟨q95xRead39,q95xRead40⟩,q95xRead42,q95xRead43,⟨packedWord(16,17,288231475663339561,0x24406300e6f20a01050000000000004880244063003180737839be49ff24ff),packedWord(16,19,288231475663339708,0xa1c06ef040af248dc491b80000000000050e00a1c06ef00dde0815e102be908ed211d)⟩,⟨packedWord(16,26,288233595861708542,0xafe4a76bdbf3bad87ea69683f58513192144c64afe4a76bf929daf6fceebdbf3bad87ea6b61fa9a5a0fd69683f50000000000000),packedWord(16,26,288233595863594211,0xafe4b52bdbf71ad87f7a9684288513236144c8dafe4b52bf92d4af6fdc6bdbf71ad87f7ab61fdea5a10a29684280000000000000)⟩,⟨packedWord(16,24,288233595896593405,0xabb681ab466ca972f9a1d35e823799823799abb681abb681ab466cab466ca972f9a972f9a1d35ea1d35e000000000000),packedWord(16,24,288233595898479115,0xabb68eab4679a97306a1d36b8237a38237a3abb68eabb68eab4679ab4679a97306a97306a1d36ba1d36b000000000000)⟩⟩,⟨⟨packedWord(16,32,288230380236805528,0x1115afe924bf74ca3b9eef20568f3483683597a1683597a1683597a1683597a1683597a1683597a1683597a1683597a1683597a1a380430477fb7cf3),packedWord(16,31,288230381985148218,0x1cc53803798a7006f314e00de629c01bcc53803798a7006f314e00de629c01bcc53803798a7006f314e00d),packedWord(16,32,288230380956886393,0xb7cc22217ef44c62577adf7343c00b86ea8de976ea8de976ea8de976ea8de976ea8de976ea8de976ea8de976ea8de976ea8de9792afc03078bf9b41),packedWord(16,32,288230380956886394,0xb7cc22217ef44c62577adf7343c00b86ea8de976ea8de976ea8de976ea8de976ea8de976ea8de976ea8de976ea8de976ea8de9792afc03078bf9b41)⟩,⟨packedWord(16,35,288230422198904367,0x2dfe49474c530e56527d5d82c67323e9b7ce647d36f8bd9aa13fac096fcdf2f66a84feb025bf37cc530e5652c096fcdf4fabb058cb025bf37e746d91684f59a0720),packedWord(16,35,288230440748417298,0x1262709e754afc3e4dc989c279d52bf0f937262709e754afc3e4dc989c279d52bf0f937262709e754afc3e4dc989c279d),packedWord(16,35,288230424265871502,0x72bcbbe01274f3188add23fe5f6efd3f591047b8dbd1a8e069c5ce70f50376a381a71739c3d40dda8e069c5ce70f50376a381a71739c3d40de47257ab8d49115f75),packedWord(16,35,288230424265871503,0x72bcbbe01274f3188add23fe5f6efd3f591047b8dbd1a8e069c5ce70f50376a381a71739c3d40dda8e069c5ce70f50376a381a71739c3d40de47257ab8d49115f75)⟩,⟨packedWord(16,21,288231475661321459,0xf6355fade07ce6efd4291bf60bdfb05fd8d57ec6abf5bc0fade07ce6efe7377ea148f50a440000000000),packedWord(16,19,288231475662889233,0xdbbf5b6a5365b568760aacf5559eb6efd6ddfadb529b6a5365b56cb6ad0ec1a1d80000000000),packedWord(16,20,288231475662386258,0xe89a4e8278e6256dd24ab4cd2b4cd2e89a4e89a4e8278e8278e6256e6256dd24add24a0000000000),packedWord(16,20,288231475662386259,0xe89a4e8278e6256dd24ab4cd2b4cd2e89a4e89a4e8278e8278e6256e6256dd24add24a0000000000)⟩,⟨packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩,⟨packedWord(16,26,288231475602698348,0xe722be39a1c38e3fe733661062ae7b562c5782de7317979cc5e5e6ba6239ae988e4a4097929025db498576d261518bbee4000000),packedWord(16,24,288231475652711830,0xa20c3ca1a1799fc51c976bba7201aa7dfb7ea213bda213bda1c387a1c387a05da0a05da09a17c09a17c0000000000000),packedWord(16,25,288231475637767407,0xc2e0d661385630107f16dc6da8ec256cb3af330bc5c785e2e3c29ad8e14d6c703838f81c1c7b923a95c91d482ebca0000000),packedWord(16,25,288231475637767408,0xc2e0d661385630107f16dc6da8ec256cb3af330bc5c785e2e3c29ad8e14d6c703838f81c1c7b923a95c91d482ebca0000000)⟩⟩,⟨packedWord(16,26,288233595861708542,0xafe4a76bdbf3bad87ea69683f58513192144c64afe4a76bf929daf6fceebdbf3bad87ea6b61fa9a5a0fd69683f50000000000000),packedWord(16,24,288233595898479115,0xabb68eab4679a97306a1d36b8237a38237a3abb68eabb68eab4679ab4679a97306a97306a1d36ba1d36b000000000000),packedWord(16,25,288233595885978172,0xadf74a56c272eae9b4f47c45183c70541e382ab7dd295bee94ad84e5d6c272eae9b4f574da7a3e228d1f1144000000000000),packedWord(16,25,288233595885978173,0xadf74a56c272eae9b4f47c45183c70541e382ab7dd295bee94ad84e5d6c272eae9b4f574da7a3e228d1f1144000000000000)⟩,⟨packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩,⟨⟨packedWord(16,41,288240748902917111,0x10988afcf90000000000042622bf3e4000000000010988afcf90000000000042622bf3e4000000000010988afcf90),packedWord(16,41,288241889362473864,0xa59176a860d2c8bb543069645daa1834b22ed50c1a59176a860d2c8bb5430400000000014b22ed50c1000000000052c8bb5430400000000014b22ed50c1000000000052c8bb5430400000000014b22ed50c1),packedWord(16,41,288241289418488719,0x45d7b95bfc22ebdcadfe1175ee56ff08baf72b7f845d7b95bfc22ebdcadfe00000000001279f467675000000000049e7d19d9d40000000001279f467675000000000049e7d19d9d40000000001279f467675),packedWord(16,41,288241289418488720,0x45d7b95bfc22ebdcadfe1175ee56ff08baf72b7f845d7b95bfc22ebdcadfe00000000001279f467675000000000049e7d19d9d40000000001279f467675000000000049e7d19d9d40000000001279f467675)⟩,⟨packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩,packedWord(16,0,288230376151711744,0x0),packedWord(16,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q95xLeafValid : q95xLeaf.Valid 16 := ⟨⟨⟨q95xRead2Ok,q95xRead4Ok⟩,⟨q95xRead5Ok,q95xRead6Ok⟩,⟨q95xRead8Ok,q95xRead9Ok⟩,⟨q95xRead11Ok,q95xRead13Ok⟩,⟨⟨q95xRead15Ok,⟨q95xRead17Ok,q95xRead18Ok⟩⟩,⟨q95xRead20Ok,⟨q95xRead22Ok,q95xRead23Ok⟩⟩⟩,⟨q95xRead25Ok,q95xRead27Ok⟩,⟨q95xRead29Ok,q95xRead31Ok⟩⟩,⟨⟨q95xRead33Ok,(by intro t ht; cases ht)⟩,⟨⟨q95xRead35Ok,q95xRead37Ok⟩,⟨q95xRead39Ok,q95xRead40Ok⟩,q95xRead42Ok,q95xRead43Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q95xCheck : Wide.direct q95xLeaf 16 pMidEight .post q95xInput = true := by decide +kernel
theorem q95xDone  : Solved pMidEight .post 1 16 q95xInput := Wide.direct_correct q95xLeafValid q95xCheck
end FreeOrder.FullInfo.Packed.GenEightPost
