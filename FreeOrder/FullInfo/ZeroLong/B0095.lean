import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page24
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile49152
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
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q95xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q95xRead1Ok : q95xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q95xRead2 : Source := (q95xRead1.block 14 0x2000800060004000800060004000200000008000600040002000000)
private theorem q95xRead2Ok : q95xRead2.Valid 14 Sample.v := (q95xRead1Ok.block (m:=14) (code:=0x2000800060004000800060004000200000008000600040002000000) (by decide +kernel))
private def q95xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q95xRead3Ok : q95xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q95xRead4 : Source := (q95xRead3.block 14 0x2000800060004000800060004000200000008000600040002000000)
private theorem q95xRead4Ok : q95xRead4.Valid 14 Sample.v := (q95xRead3Ok.block (m:=14) (code:=0x2000800060004000800060004000200000008000600040002000000) (by decide +kernel))
private def q95xRead5 : Source := (Grid.page0.discount.pull 14 0x804020100804020100808040201008)
private theorem q95xRead5Ok : q95xRead5.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x804020100804020100808040201008)
private def q95xRead6 : Source := (Grid.page0.discount.pull 14 0xa05028140a05028140a09048241209)
private theorem q95xRead6Ok : q95xRead6.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0xa05028140a05028140a09048241209)
private def q95xRead7 : Source := (Grid.page10240.discount.pull 14 0x1daed76bb5daed76bb5daed76bb5daed)
private theorem q95xRead7Ok : q95xRead7.Valid 14 Sample.v :=
  (Grid.verified10240.1.pullFull 14 0x1daed76bb5daed76bb5daed76bb5daed)
private def q95xRead8 : Source := (Grid.page10240.discount.pull 14 0x1dcee773b9dcee773b9dcee773b9dcee)
private theorem q95xRead8Ok : q95xRead8.Valid 14 Sample.v :=
  (Grid.verified10240.1.pullFull 14 0x1dcee773b9dcee773b9dcee773b9dcee)
private def q95xRead9 : Source := ((Grid.page4096.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page17920.discount))
private theorem q95xRead9Ok : q95xRead9.Valid 2048 Sample.v := ((Grid.verified4096.1.append Grid.verified5632.1).append (Grid.verified11776.1.append Grid.verified17920.1))
private def q95xRead10 : Source := (q95xRead9.block 14 0xed00ed00ed00ed00ed00ed00ed00ed00ed07ed05ed03ed00ed00ed)
private theorem q95xRead10Ok : q95xRead10.Valid 14 Sample.v := (q95xRead9Ok.block (m:=14) (code:=0xed00ed00ed00ed00ed00ed00ed00ed00ed07ed05ed03ed00ed00ed) (by decide +kernel))
private def q95xRead11 : Source := (((Grid.page48640.discount.append 512 Grid.page54784.discount).append 1024 (Grid.page60928.discount.append 512 Grid.page67072.discount)).append 2048 ((Grid.page73216.discount.append 512 Grid.page36352.discount).append 1024 (Grid.page42496.discount.append 512 Grid.page30208.discount)))
private theorem q95xRead11Ok : q95xRead11.Valid 4096 Sample.v := (((Grid.verified48640.1.append Grid.verified54784.1).append (Grid.verified60928.1.append Grid.verified67072.1)).append ((Grid.verified73216.1.append Grid.verified36352.1).append (Grid.verified42496.1.append Grid.verified30208.1)))
private def q95xRead12 : Source := (q95xRead11.block 14 0xffb01fb0dfb0bfb09f907f905f903f901f909f107f105f103f101f1)
private theorem q95xRead12Ok : q95xRead12.Valid 14 Sample.v := (q95xRead11Ok.block (m:=14) (code:=0xffb01fb0dfb0bfb09f907f905f903f901f909f107f105f103f101f1) (by decide +kernel))
private def q95xRead13 : Source := ((Grid.aux24576.phi.pull 10 0xc06030180c0e070381c0e).append 10 (Grid.aux49152.phi.pull 4 0x20100804))
private theorem q95xRead13Ok : q95xRead13.Valid 14 Sample.phi :=
  ((Grid.certified24576.phi.short 10 0xc06030180c0e070381c0e (by decide +kernel)).append (Grid.certified49152.phi.short 4 0x20100804 (by decide +kernel)))
private def q95xRead14 : Source := ((Grid.aux24576.dphi.pull 10 0xc06030180c0e070381c0e).append 10 (Grid.aux49152.dphi.pull 4 0x20100804))
private theorem q95xRead14Ok : q95xRead14.Valid 14 Sample.dphi :=
  ((Grid.certified24576.dphi.short 10 0xc06030180c0e070381c0e (by decide +kernel)).append (Grid.certified49152.dphi.short 4 0x20100804 (by decide +kernel)))
private def q95xRead15 : Source := ((Grid.aux24576.dphi.pull 10 0xe070381c0e0f0783c1e0f).append 10 (Grid.aux49152.dphi.pull 4 0x28140a05))
private theorem q95xRead15Ok : q95xRead15.Valid 14 Sample.dphi :=
  ((Grid.certified24576.dphi.short 10 0xe070381c0e0f0783c1e0f (by decide +kernel)).append (Grid.certified49152.dphi.short 4 0x28140a05 (by decide +kernel)))
private def q95xRead16 : Source := (((Grid.aux63232.phi.append 256 Grid.aux69376.phi).append 512 (Grid.aux73728.phi.append 256 Grid.aux75520.phi)).append 1024 (Grid.aux81664.phi.append 256 Grid.aux87808.phi))
private theorem q95xRead16Ok : q95xRead16.Valid 1536 Sample.phi := (((Grid.certified63232.phi.append Grid.certified69376.phi).append (Grid.certified73728.phi.append Grid.certified75520.phi)).append (Grid.certified81664.phi.append Grid.certified87808.phi))
private def q95xRead17 : Source := (q95xRead16.block 14 0x1130513041303130513041303130113001302120212021201130013)
private theorem q95xRead17Ok : q95xRead17.Valid 14 Sample.phi := (q95xRead16Ok.block (m:=14) (code:=0x1130513041303130513041303130113001302120212021201130013) (by decide +kernel))
private def q95xRead18 : Source := (((Grid.aux63232.dphi.append 256 Grid.aux69376.dphi).append 512 (Grid.aux73728.dphi.append 256 Grid.aux75520.dphi)).append 1024 (Grid.aux81664.dphi.append 256 Grid.aux87808.dphi))
private theorem q95xRead18Ok : q95xRead18.Valid 1536 Sample.dphi := (((Grid.certified63232.dphi.append Grid.certified69376.dphi).append (Grid.certified73728.dphi.append Grid.certified75520.dphi)).append (Grid.certified81664.dphi.append Grid.certified87808.dphi))
private def q95xRead19 : Source := (q95xRead18.block 14 0x1130513041303130513041303130113001302120212021201130013)
private theorem q95xRead19Ok : q95xRead19.Valid 14 Sample.dphi := (q95xRead18Ok.block (m:=14) (code:=0x1130513041303130513041303130113001302120212021201130013) (by decide +kernel))
private def q95xRead20 : Source := (q95xRead18.block 14 0x1140514041403140514041403140114001402130213021301140014)
private theorem q95xRead20Ok : q95xRead20.Valid 14 Sample.dphi := (q95xRead18Ok.block (m:=14) (code:=0x1140514041403140514041403140114001402130213021301140014) (by decide +kernel))
private def q95xRead21 : Source := ((Grid.aux24576.sinc.pull 10 0xc06030180c0e070381c0e).append 10 (Grid.aux49152.sinc.pull 4 0x20100804))
private theorem q95xRead21Ok : q95xRead21.Valid 14 Sample.sinc :=
  ((Grid.certified24576.sinc.short 10 0xc06030180c0e070381c0e (by decide +kernel)).append (Grid.certified49152.sinc.short 4 0x20100804 (by decide +kernel)))
private def q95xRead22 : Source := (((Grid.aux63232.sinc.append 256 Grid.aux69376.sinc).append 512 (Grid.aux73728.sinc.append 256 Grid.aux75520.sinc)).append 1024 (Grid.aux81664.sinc.append 256 Grid.aux87808.sinc))
private theorem q95xRead22Ok : q95xRead22.Valid 1536 Sample.sinc := (((Grid.certified63232.sinc.append Grid.certified69376.sinc).append (Grid.certified73728.sinc.append Grid.certified75520.sinc)).append (Grid.certified81664.sinc.append Grid.certified87808.sinc))
private def q95xRead23 : Source := (q95xRead22.block 14 0x1140514041403140514041403140114001402130213021301140014)
private theorem q95xRead23Ok : q95xRead23.Valid 14 Sample.sinc := (q95xRead22Ok.block (m:=14) (code:=0x1140514041403140514041403140114001402130213021301140014) (by decide +kernel))
private def q95xRead24 : Source := ((Grid.aux24576.th.pull 10 0xc06030180c0e070381c0e).append 10 (Grid.aux49152.th.pull 4 0x20100804))
private theorem q95xRead24Ok : q95xRead24.Valid 14 Sample.th :=
  ((Grid.certified24576.th.short 10 0xc06030180c0e070381c0e (by decide +kernel)).append (Grid.certified49152.th.short 4 0x20100804 (by decide +kernel)))
private def q95xRead25 : Source := (((Grid.aux63232.th.append 256 Grid.aux69376.th).append 512 (Grid.aux73728.th.append 256 Grid.aux75520.th)).append 1024 (Grid.aux81664.th.append 256 Grid.aux87808.th))
private theorem q95xRead25Ok : q95xRead25.Valid 1536 Sample.th := (((Grid.certified63232.th.append Grid.certified69376.th).append (Grid.certified73728.th.append Grid.certified75520.th)).append (Grid.certified81664.th.append Grid.certified87808.th))
private def q95xRead26 : Source := (q95xRead25.block 14 0x1140514041403140514041403140114001402130213021301140014)
private theorem q95xRead26Ok : q95xRead26.Valid 14 Sample.th := (q95xRead25Ok.block (m:=14) (code:=0x1140514041403140514041403140114001402130213021301140014) (by decide +kernel))
private def q95xRead27 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q95xRead27Ok : q95xRead27.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q95xRead28 : Source := (q95xRead27.block 14 0x2000800060004000800060004000200000008000600040002000000)
private theorem q95xRead28Ok : q95xRead28.Valid 14 Sample.v := (q95xRead27Ok.block (m:=14) (code:=0x2000800060004000800060004000200000008000600040002000000) (by decide +kernel))
private def q95xRead29 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q95xRead29Ok : q95xRead29.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q95xRead30 : Source := (q95xRead29.block 14 0x2000800060004000800060004000200000008000600040002000000)
private theorem q95xRead30Ok : q95xRead30.Valid 14 Sample.U := (q95xRead29Ok.block (m:=14) (code:=0x2000800060004000800060004000200000008000600040002000000) (by decide +kernel))
private def q95xRead31 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q95xRead31Ok : q95xRead31.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q95xRead32 : Source := (q95xRead31.block 14 0x2010801060104010801060104010201000108010601040102010001)
private theorem q95xRead32Ok : q95xRead32.Valid 14 Sample.U := (q95xRead31Ok.block (m:=14) (code:=0x2010801060104010801060104010201000108010601040102010001) (by decide +kernel))
private def q95xRead33 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q95xRead33Ok : q95xRead33.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q95xRead34 : Source := (q95xRead33.block 14 0x2000800060004000800060004000200000008000600040002000000)
private theorem q95xRead34Ok : q95xRead34.Valid 14 Sample.U := (q95xRead33Ok.block (m:=14) (code:=0x2000800060004000800060004000200000008000600040002000000) (by decide +kernel))
private def q95xRead35 : Source := (q95xRead33.block 14 0x2010801060104010801060104010201000108010601040102010001)
private theorem q95xRead35Ok : q95xRead35.Valid 14 Sample.U := (q95xRead33Ok.block (m:=14) (code:=0x2010801060104010801060104010201000108010601040102010001) (by decide +kernel))
private def q95xRead36 : Source := (Grid.page0.discount.pull 14 0x86432190c86432190c86432190c8643)
private theorem q95xRead36Ok : q95xRead36.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x86432190c86432190c86432190c8643)
private def q95xRead37 : Source := (Grid.page0.discount.pull 14 0x806030180c06030180c0c06030180c)
private theorem q95xRead37Ok : q95xRead37.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x806030180c06030180c0c06030180c)
def q95xInput : Cubes := ⟨⟨⟨packedWord(14,43,288248518093570048,0xc0000000006000000000090000000000c0000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(14,43,288250167361011712,0xc0000000006000000000090000000000c0000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(14,32,288230378350734999,0x83126e9883126e9883126e9883126e9883126e98),true⟩,⟨packedWord(14,0,288230382748781511,0x0),true⟩⟩,⟨⟨packedWord(14,53,289880605666050048,0x23274000000001193a0000000008c9d000000000464e8000000000bb7c0000000005dbe0000000002edf000000000176f8000000000bb7c000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(14,54,291529735668760576,0x8c9d000000000232740000000008c9d000000000232740000000002edf0000000000bb7c0000000002edf0000000000bb7c0000000002edf00000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(14,39,288230925907525632,0x4000000000800000000100000000020000000004000000000800000000100000000020000000004000000000800000000100000000020000000004000000000),true⟩,⟨packedWord(14,0,288231475663339520,0x0),true⟩⟩⟩
def q95xLeaf : LeafData := ⟨⟨⟨q95xRead2,q95xRead4⟩,⟨⟨packedWord(14,31,288230377225453568,0x400000008000000100000002000000040000000),true⟩,⟨q95xRead5,q95xRead6⟩⟩,⟨⟨packedWord(14,0,288233188549984256,0x0),true⟩,⟨q95xRead7,q95xRead8⟩⟩,⟨packedWord(14,0,288413628089664855,0x0),packedWord(14,48,288505254058662245,0xfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201ac000000000000000000000000000000000000000000000000000000000000)⟩,⟨q95xRead10,q95xRead12⟩,⟨⟨q95xRead13,⟨q95xRead14,q95xRead15⟩⟩,⟨q95xRead17,⟨q95xRead19,q95xRead20⟩⟩⟩,⟨q95xRead21,q95xRead23⟩,⟨q95xRead24,q95xRead26⟩,⟨⟨packedWord(14,19,288231475663339520,0x2923c00029006861062c00000000000000000080014800000000000000000100029),packedWord(14,38,288231475800273831,0x8c3b41151230ed045448c3b41151230ed045448c3b41151230ed045448c3b41151230ed045448c3b4115100000000000270a93264d825410928c3b41151230ed04544)⟩,⟨packedWord(14,46,288317670818325374,0xb1473cc39a8ec51cf30e6a3b1473cc39a8ec51cf30e6a3b1473cc39a8ec51cf30e6a3b1473cc39a8ec51cf30e6a3b1473cc39a8c319827aecc40000000000038c1a084f598b1473cc39a8ec51cf30e6a3),packedWord(14,49,288367866763424254,0x2ed5a4ac1820176f32f6a430abb7838e104df5db90a607107eede7f0e40d0776f3f6b3b4b5bb79f7744f5b5dbcf2fcd6bbaede65e9f1e5e00130a2fae860000000000001f3cfcf99c6a0f9e7c4c85d4e7cf393e946e4)⟩,⟨packedWord(14,28,288230376254267897,0x19fa5fb0000000075b4ec0fe8f994cf16434cf16434cf16434cf16434cf1643fba1ff7fba1ff7fba1ff7fba1ff7fba1ff7),packedWord(14,30,288230376334948413,0x2bac26d0aeb09b42bac26d0aeb09b42bac26d20be520182f948060be520182f948060be5201)⟩,⟨packedWord(14,40,288230376151711744,0xff80de8c54ffcebe91ca000000000000000000000000000000),true⟩,⟨packedWord(14,44,288254897401775120,0x4441939fdd67963a417412685bde1926756acce063f993d788382c193d788382c193d788382c193d788382c193d788382c10000000000000000000000000000000000000000000000000000000),true⟩⟩⟩,⟨⟨q95xRead28,none⟩,⟨⟨q95xRead30,q95xRead32⟩,⟨q95xRead34,q95xRead35⟩,q95xRead36,q95xRead37,⟨packedWord(14,15,288231475663339561,0x737800001220c600000091063039be0a0000001220c60737c140),packedWord(14,17,288231475663339708,0x815e00000143837780000028706ef102be48dc0000014383778815f246e)⟩,⟨packedWord(14,24,288233595896593250,0x823791ab4639a972d7a1d345ab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000),packedWord(14,24,288233595898478960,0x82379bab4647a972e4a1d351ab4647a972e4a1d35182379b000000ab4647a972e4a1d35182379b000000)⟩,⟨packedWord(14,22,288233595905127318,0x7e6f1697ee8a43b4e73b60a5fba290ed39ced81f9bc500000297ee8a43b4e73b607e6f1400000),packedWord(14,22,288233595907013038,0x7e6f2297eeba43b5a73b63a5fbae90ed69ced8df9bc800000297eeba43b5a73b637e6f2000000)⟩⟩,⟨⟨packedWord(14,28,288230376254267897,0x19fa5fb0000000075b4ec0fe8f994cf16434cf16434cf16434cf16434cf1643fba1ff7fba1ff7fba1ff7fba1ff7fba1ff7),packedWord(14,30,288230376334948413,0x2bac26d0aeb09b42bac26d0aeb09b42bac26d20be520182f948060be520182f948060be5201),packedWord(14,29,288230376283219930,0x26ffa8a000000002f1d5d8316fa7cd7231906b918c835c8c641ae46320d723191547316faa398b7d51cc5bea8e62df547316f),packedWord(14,29,288230376283219931,0x26ffa8a000000002f1d5d8316fa7cd7231906b918c835c8c641ae46320d723191547316faa398b7d51cc5bea8e62df547316f)⟩,⟨packedWord(14,35,288230425144886764,0x16e346be08000000001a253b75270a683a30000000000d129dba9385341d18b71a35f0614d1544521039c2af42073855e840e70abd6e346be0c29a2a88a),packedWord(14,37,288230460723023800,0x21bedfb5210df6fda9086fb7ed48437dbf6a421bedfb5210dcc38ece86e61c76743730e3b3a1b9871d9d0dcc38ece),packedWord(14,35,288230438195405901,0x10ce7358a000000000146d95094557d7b6c978c403903e07e01319d520321f852896797b26c9fa7e7202f7d6ce405efad9c80bdf5b39017beb67202f7d6),packedWord(14,35,288230438195405902,0x10ce7358a000000000146d95094557d7b6c978c403903e07e01319d520321f852896797b26c9fa7e7202f7d6ce405efad9c80bdf5b39017beb67202f7d6)⟩,⟨packedWord(14,19,288231475662889226,0x2ab3d6da94d96d5a1d836d4a6cb6ad0ec1559e800006da94d96d5a1d82ab3d00000),packedWord(14,17,288231475663239051,0x261cd8780c20d5d3c30f01841aba784c39800018780c20d5d3c261cc0000),packedWord(14,18,288231475663126820,0xa15e33cd2cd69b1584cf34b35a6c56128578000033cd2cd69b1584a15e00000),packedWord(14,18,288231475663126821,0xa15e33cd2cd69b1584cf34b35a6c56128578000033cd2cd69b1584a15e00000)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨packedWord(14,29,288231475213192363,0x24c0d781ab61bf0d2ae7d9e31ba62f5872851a8856eacbf45f0d35e48780000001acc2360d5741bc68a65f72fabf21ad691322),packedWord(14,26,288231475613094259,0x6a27a2efaed8abb69b4ab26994bf337e2f62a53b6229ae539ece0000002fdbe2fbe9b052eb9adbaa47d157f3455),packedWord(14,28,288231475503815512,0x618d9db970f87395241438b54a3b978a4c6967278190900c3762f2e1000000097d647e974a54f9458f358727b324c0b67f),packedWord(14,28,288231475503815513,0x618d9db970f87395241438b54a3b978a4c6967278190900c3762f2e1000000097d647e974a54f9458f358727b324c0b67f)⟩⟩,⟨packedWord(14,24,288233595896593250,0x823791ab4639a972d7a1d345ab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000),packedWord(14,22,288233595907013038,0x7e6f2297eeba43b5a73b63a5fbae90ed69ced8df9bc800000297eeba43b5a73b637e6f2000000),packedWord(14,23,288233595903250502,0x201b23d4608aa6f7833efe76a3045537bc19f7f3b00d91c0000054608aa6f7833efe7601b23800000),packedWord(14,23,288233595903250503,0x201b23d4608aa6f7833efe76a3045537bc19f7f3b00d91c0000054608aa6f7833efe7601b23800000)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨⟨packedWord(14,0,288413628089664855,0x0),packedWord(14,48,288505254058662245,0xfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201acfa00000201ac000000000000000000000000000000000000000000000000000000000000),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q95xLeafValid : q95xLeaf.Valid 14 := ⟨⟨⟨q95xRead2Ok,q95xRead4Ok⟩,⟨q95xRead5Ok,q95xRead6Ok⟩,⟨q95xRead7Ok,q95xRead8Ok⟩,⟨q95xRead10Ok,q95xRead12Ok⟩,⟨⟨q95xRead13Ok,⟨q95xRead14Ok,q95xRead15Ok⟩⟩,⟨q95xRead17Ok,⟨q95xRead19Ok,q95xRead20Ok⟩⟩⟩,⟨q95xRead21Ok,q95xRead23Ok⟩,⟨q95xRead24Ok,q95xRead26Ok⟩⟩,⟨⟨q95xRead28Ok,(by intro t ht; cases ht)⟩,⟨⟨q95xRead30Ok,q95xRead32Ok⟩,⟨q95xRead34Ok,q95xRead35Ok⟩,q95xRead36Ok,q95xRead37Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q95xCheck : Wide.crossing q95xLeaf 14 pMiddleZero .long q95xInput = true := by decide +kernel
theorem q95xDone  : Solved pMiddleZero .long 1 14 q95xInput := Wide.crossing_correct q95xLeafValid q95xCheck
end FreeOrder.FullInfo.Packed.GenZeroLong
