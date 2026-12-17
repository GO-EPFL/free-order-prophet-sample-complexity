import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page39
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile53248
import FreeOrder.FullInfo.HighGrid.Tile59392
import FreeOrder.FullInfo.HighGrid.Tile62464
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile68608
import FreeOrder.FullInfo.HighGrid.Tile74752
import FreeOrder.FullInfo.HighGrid.Tile79360
import FreeOrder.FullInfo.HighGrid.Tile80896
import FreeOrder.FullInfo.HighGrid.Tile87040
import FreeOrder.FullInfo.HighGrid.Tile92672
import FreeOrder.FullInfo.HighGrid.Tile93184
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page16
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page19
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page28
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
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q579xRead1 : Source := (((Grid.page61440.discount.append 512 Grid.page67584.discount).append 1024 (Grid.page73728.discount.append 512 Grid.page79872.discount)).append 2048 (Grid.page86016.discount.append 512 Grid.page92160.discount))
private theorem q579xRead1Ok : q579xRead1.Valid 3072 Sample.v := (((Grid.verified61440.1.append Grid.verified67584.1).append (Grid.verified73728.1.append Grid.verified79872.1)).append (Grid.verified86016.1.append Grid.verified92160.1))
private def q579xRead2 : Source := (q579xRead1.block 14 0x80006000400020000000a000a0008000a0008000600040002000000)
private theorem q579xRead2Ok : q579xRead2.Valid 14 Sample.v := (q579xRead1Ok.block (m:=14) (code:=0x80006000400020000000a000a0008000a0008000600040002000000) (by decide +kernel))
private def q579xRead3 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 (Grid.page92160.discount.append 512 Grid.page98304.discount))
private theorem q579xRead3Ok : q579xRead3.Valid 3072 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append (Grid.verified92160.1.append Grid.verified98304.1))
private def q579xRead4 : Source := (q579xRead3.block 14 0x80006000400020000000a000a0008000a0008000600040002000000)
private theorem q579xRead4Ok : q579xRead4.Valid 14 Sample.v := (q579xRead3Ok.block (m:=14) (code:=0x80006000400020000000a000a0008000a0008000600040002000000) (by decide +kernel))
private def q579xRead5 : Source := (Grid.page0.discount.pull 14 0x124924924924a4492492492492492492)
private theorem q579xRead5Ok : q579xRead5.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x124924924924a4492492492492492492)
private def q579xRead6 : Source := (Grid.page0.discount.pull 14 0x1269349a4d26a549a4d269349a4d2693)
private theorem q579xRead6Ok : q579xRead6.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x1269349a4d26a549a4d269349a4d2693)
private def q579xRead7 : Source := (((Grid.page4608.discount.pull 7 0x6e371b8dc6e371b8).append 7 (Grid.page5120.discount.slice 130 1)).append 8 (Grid.page4608.discount.pull 6 0x371b8dc6e371b8))
private theorem q579xRead7Ok : q579xRead7.Valid 14 Sample.v :=
  (((Grid.verified4608.1.pullFull 7 0x6e371b8dc6e371b8).append (Grid.verified5120.1.slice (i:=130) (m:=1) (by decide +kernel))).append (Grid.verified4608.1.pullFull 6 0x371b8dc6e371b8))
private def q579xRead8 : Source := (((Grid.page4608.discount.pull 7 0x6e773b9dcee773b9).append 7 (Grid.page5120.discount.slice 131 1)).append 8 (Grid.page4608.discount.pull 6 0x373b9dcee773b9))
private theorem q579xRead8Ok : q579xRead8.Valid 14 Sample.v :=
  (((Grid.verified4608.1.pullFull 7 0x6e773b9dcee773b9).append (Grid.verified5120.1.slice (i:=131) (m:=1) (by decide +kernel))).append (Grid.verified4608.1.pullFull 6 0x373b9dcee773b9))
private def q579xRead9 : Source := (((Grid.page0.discount.append 512 Grid.page1536.discount).append 1024 (Grid.page7680.discount.append 512 Grid.page13824.discount)).append 2048 (Grid.page19968.discount.append 512 Grid.page26112.discount))
private theorem q579xRead9Ok : q579xRead9.Valid 3072 Sample.v := (((Grid.verified0.1.append Grid.verified1536.1).append (Grid.verified7680.1.append Grid.verified13824.1)).append (Grid.verified19968.1.append Grid.verified26112.1))
private def q579xRead10 : Source := (q579xRead9.block 14 0xba909a907a905a903a90000)
private theorem q579xRead10Ok : q579xRead10.Valid 14 Sample.v := (q579xRead9Ok.block (m:=14) (code:=0xba909a907a905a903a90000) (by decide +kernel))
private def q579xRead11 : Source := ((((Grid.page27136.discount.append 512 Grid.page33280.discount).append 1024 (Grid.page39424.discount.append 512 Grid.page45568.discount)).append 2048 ((Grid.page51712.discount.append 512 Grid.page57856.discount).append 1024 (Grid.page38400.discount.append 512 Grid.page44544.discount))).append 4096 (((Grid.page13824.discount.append 512 Grid.page19968.discount).append 1024 (Grid.page26112.discount.append 512 Grid.page32256.discount)).append 2048 Grid.page12288.discount))
private theorem q579xRead11Ok : q579xRead11.Valid 6656 Sample.v := ((((Grid.verified27136.1.append Grid.verified33280.1).append (Grid.verified39424.1.append Grid.verified45568.1)).append ((Grid.verified51712.1.append Grid.verified57856.1).append (Grid.verified38400.1.append Grid.verified44544.1))).append (((Grid.verified13824.1.append Grid.verified19968.1).append (Grid.verified26112.1.append Grid.verified32256.1)).append Grid.verified12288.1))
private def q579xRead12 : Source := (q579xRead11.block 14 0x186c17e915e913e911e90dc90fe90de90ba809a807a805a803a801a8)
private theorem q579xRead12Ok : q579xRead12.Valid 14 Sample.v := (q579xRead11Ok.block (m:=14) (code:=0x186c17e915e913e911e90dc90fe90de90ba809a807a805a803a801a8) (by decide +kernel))
private def q579xRead13 : Source := ((Grid.aux39936.phi.append 256 Grid.aux53248.phi).append 512 (Grid.aux59392.phi.append 256 Grid.aux79616.phi))
private theorem q579xRead13Ok : q579xRead13.Valid 1024 Sample.phi := ((Grid.certified39936.phi.append Grid.certified53248.phi).append (Grid.certified59392.phi.append Grid.certified79616.phi))
private def q579xRead14 : Source := (q579xRead13.block 14 0x3930116011601160116023601160116005700570057005700570057)
private theorem q579xRead14Ok : q579xRead14.Valid 14 Sample.phi := (q579xRead13Ok.block (m:=14) (code:=0x3930116011601160116023601160116005700570057005700570057) (by decide +kernel))
private def q579xRead15 : Source := ((Grid.aux39936.dphi.append 256 Grid.aux53248.dphi).append 512 (Grid.aux59392.dphi.append 256 Grid.aux79616.dphi))
private theorem q579xRead15Ok : q579xRead15.Valid 1024 Sample.dphi := ((Grid.certified39936.dphi.append Grid.certified53248.dphi).append (Grid.certified59392.dphi.append Grid.certified79616.dphi))
private def q579xRead16 : Source := (q579xRead15.block 14 0x3930116011601160116023601160116005700570057005700570057)
private theorem q579xRead16Ok : q579xRead16.Valid 14 Sample.dphi := (q579xRead15Ok.block (m:=14) (code:=0x3930116011601160116023601160116005700570057005700570057) (by decide +kernel))
private def q579xRead17 : Source := (q579xRead15.block 14 0x3940117011701170117023701170117005800580058005800580058)
private theorem q579xRead17Ok : q579xRead17.Valid 14 Sample.dphi := (q579xRead15Ok.block (m:=14) (code:=0x3940117011701170117023701170117005800580058005800580058) (by decide +kernel))
private def q579xRead18 : Source := (((Grid.aux62464.phi.append 256 Grid.aux65536.phi).append 512 (Grid.aux87040.phi.append 256 Grid.aux92928.phi)).append 1024 ((Grid.aux93184.phi.append 256 Grid.aux68608.phi).append 512 (Grid.aux74752.phi.append 256 Grid.aux80896.phi)))
private theorem q579xRead18Ok : q579xRead18.Valid 2048 Sample.phi := (((Grid.certified62464.phi.append Grid.certified65536.phi).append (Grid.certified87040.phi.append Grid.certified92928.phi)).append ((Grid.certified93184.phi.append Grid.certified68608.phi).append (Grid.certified74752.phi.append Grid.certified80896.phi)))
private def q579xRead19 : Source := (q579xRead18.block 14 0x24807480648054800480448037e0248015601560156015601560048)
private theorem q579xRead19Ok : q579xRead19.Valid 14 Sample.phi := (q579xRead18Ok.block (m:=14) (code:=0x24807480648054800480448037e0248015601560156015601560048) (by decide +kernel))
private def q579xRead20 : Source := (((Grid.aux62464.dphi.append 256 Grid.aux65536.dphi).append 512 (Grid.aux87040.dphi.append 256 Grid.aux92928.dphi)).append 1024 ((Grid.aux93184.dphi.append 256 Grid.aux68608.dphi).append 512 (Grid.aux74752.dphi.append 256 Grid.aux80896.dphi)))
private theorem q579xRead20Ok : q579xRead20.Valid 2048 Sample.dphi := (((Grid.certified62464.dphi.append Grid.certified65536.dphi).append (Grid.certified87040.dphi.append Grid.certified92928.dphi)).append ((Grid.certified93184.dphi.append Grid.certified68608.dphi).append (Grid.certified74752.dphi.append Grid.certified80896.dphi)))
private def q579xRead21 : Source := (q579xRead20.block 14 0x24807480648054800480448037e0248015601560156015601560048)
private theorem q579xRead21Ok : q579xRead21.Valid 14 Sample.dphi := (q579xRead20Ok.block (m:=14) (code:=0x24807480648054800480448037e0248015601560156015601560048) (by decide +kernel))
private def q579xRead22 : Source := (q579xRead20.block 14 0x24907490649054900490449037f0249015701570157015701570049)
private theorem q579xRead22Ok : q579xRead22.Valid 14 Sample.dphi := (q579xRead20Ok.block (m:=14) (code:=0x24907490649054900490449037f0249015701570157015701570049) (by decide +kernel))
private def q579xRead23 : Source := ((Grid.aux39936.sinc.append 256 Grid.aux53248.sinc).append 512 (Grid.aux59392.sinc.append 256 Grid.aux79616.sinc))
private theorem q579xRead23Ok : q579xRead23.Valid 1024 Sample.sinc := ((Grid.certified39936.sinc.append Grid.certified53248.sinc).append (Grid.certified59392.sinc.append Grid.certified79616.sinc))
private def q579xRead24 : Source := (q579xRead23.block 14 0x3930116011601160116023601160116005700570057005700570057)
private theorem q579xRead24Ok : q579xRead24.Valid 14 Sample.sinc := (q579xRead23Ok.block (m:=14) (code:=0x3930116011601160116023601160116005700570057005700570057) (by decide +kernel))
private def q579xRead25 : Source := (((Grid.aux62464.sinc.append 256 Grid.aux65536.sinc).append 512 (Grid.aux87040.sinc.append 256 Grid.aux92928.sinc)).append 1024 ((Grid.aux93184.sinc.append 256 Grid.aux68608.sinc).append 512 (Grid.aux74752.sinc.append 256 Grid.aux80896.sinc)))
private theorem q579xRead25Ok : q579xRead25.Valid 2048 Sample.sinc := (((Grid.certified62464.sinc.append Grid.certified65536.sinc).append (Grid.certified87040.sinc.append Grid.certified92928.sinc)).append ((Grid.certified93184.sinc.append Grid.certified68608.sinc).append (Grid.certified74752.sinc.append Grid.certified80896.sinc)))
private def q579xRead26 : Source := (q579xRead25.block 14 0x24907490649054900490449037f0249015701570157015701570049)
private theorem q579xRead26Ok : q579xRead26.Valid 14 Sample.sinc := (q579xRead25Ok.block (m:=14) (code:=0x24907490649054900490449037f0249015701570157015701570049) (by decide +kernel))
private def q579xRead27 : Source := ((Grid.aux39936.th.append 256 Grid.aux53248.th).append 512 (Grid.aux59392.th.append 256 Grid.aux79616.th))
private theorem q579xRead27Ok : q579xRead27.Valid 1024 Sample.th := ((Grid.certified39936.th.append Grid.certified53248.th).append (Grid.certified59392.th.append Grid.certified79616.th))
private def q579xRead28 : Source := (q579xRead27.block 14 0x3930116011601160116023601160116005700570057005700570057)
private theorem q579xRead28Ok : q579xRead28.Valid 14 Sample.th := (q579xRead27Ok.block (m:=14) (code:=0x3930116011601160116023601160116005700570057005700570057) (by decide +kernel))
private def q579xRead29 : Source := (((Grid.aux62464.th.append 256 Grid.aux65536.th).append 512 (Grid.aux87040.th.append 256 Grid.aux92928.th)).append 1024 ((Grid.aux93184.th.append 256 Grid.aux68608.th).append 512 (Grid.aux74752.th.append 256 Grid.aux80896.th)))
private theorem q579xRead29Ok : q579xRead29.Valid 2048 Sample.th := (((Grid.certified62464.th.append Grid.certified65536.th).append (Grid.certified87040.th.append Grid.certified92928.th)).append ((Grid.certified93184.th.append Grid.certified68608.th).append (Grid.certified74752.th.append Grid.certified80896.th)))
private def q579xRead30 : Source := (q579xRead29.block 14 0x24907490649054900490449037f0249015701570157015701570049)
private theorem q579xRead30Ok : q579xRead30.Valid 14 Sample.th := (q579xRead29Ok.block (m:=14) (code:=0x24907490649054900490449037f0249015701570157015701570049) (by decide +kernel))
private def q579xRead31 : Source := (((Grid.page64512.discount.append 512 Grid.page70656.discount).append 1024 (Grid.page76800.discount.append 512 Grid.page82944.discount)).append 2048 (Grid.page89088.discount.append 512 Grid.page95232.discount))
private theorem q579xRead31Ok : q579xRead31.Valid 3072 Sample.v := (((Grid.verified64512.1.append Grid.verified70656.1).append (Grid.verified76800.1.append Grid.verified82944.1)).append (Grid.verified89088.1.append Grid.verified95232.1))
private def q579xRead32 : Source := (q579xRead31.block 14 0x80006000400020000000a000a0008000a0008000600040002000000)
private theorem q579xRead32Ok : q579xRead32.Valid 14 Sample.v := (q579xRead31Ok.block (m:=14) (code:=0x80006000400020000000a000a0008000a0008000600040002000000) (by decide +kernel))
private def q579xRead33 : Source := (((Grid.page61440.price.append 512 Grid.page67584.price).append 1024 (Grid.page73728.price.append 512 Grid.page79872.price)).append 2048 (Grid.page86016.price.append 512 Grid.page92160.price))
private theorem q579xRead33Ok : q579xRead33.Valid 3072 Sample.U := (((Grid.verified61440.2.append Grid.verified67584.2).append (Grid.verified73728.2.append Grid.verified79872.2)).append (Grid.verified86016.2.append Grid.verified92160.2))
private def q579xRead34 : Source := (q579xRead33.block 14 0x80006000400020000000a000a0008000a0008000600040002000000)
private theorem q579xRead34Ok : q579xRead34.Valid 14 Sample.U := (q579xRead33Ok.block (m:=14) (code:=0x80006000400020000000a000a0008000a0008000600040002000000) (by decide +kernel))
private def q579xRead35 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 (Grid.page92160.price.append 512 Grid.page98304.price))
private theorem q579xRead35Ok : q579xRead35.Valid 3072 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append (Grid.verified92160.2.append Grid.verified98304.2))
private def q579xRead36 : Source := (q579xRead35.block 14 0x80106010401020100010a010a0108010a0108010601040102010001)
private theorem q579xRead36Ok : q579xRead36.Valid 14 Sample.U := (q579xRead35Ok.block (m:=14) (code:=0x80106010401020100010a010a0108010a0108010601040102010001) (by decide +kernel))
private def q579xRead37 : Source := (((Grid.page64512.price.append 512 Grid.page70656.price).append 1024 (Grid.page76800.price.append 512 Grid.page82944.price)).append 2048 (Grid.page89088.price.append 512 Grid.page95232.price))
private theorem q579xRead37Ok : q579xRead37.Valid 3072 Sample.U := (((Grid.verified64512.2.append Grid.verified70656.2).append (Grid.verified76800.2.append Grid.verified82944.2)).append (Grid.verified89088.2.append Grid.verified95232.2))
private def q579xRead38 : Source := (q579xRead37.block 14 0x80006000400020000000a000a0008000a0008000600040002000000)
private theorem q579xRead38Ok : q579xRead38.Valid 14 Sample.U := (q579xRead37Ok.block (m:=14) (code:=0x80006000400020000000a000a0008000a0008000600040002000000) (by decide +kernel))
private def q579xRead39 : Source := (q579xRead37.block 14 0x80106010401020100010a010a0108010a0108010601040102010001)
private theorem q579xRead39Ok : q579xRead39.Valid 14 Sample.U := (q579xRead37Ok.block (m:=14) (code:=0x80106010401020100010a010a0108010a0108010601040102010001) (by decide +kernel))
private def q579xRead40 : Source := (Grid.page512.discount.pull 14 0x375badd6eb75bab06eb75badd6eb75ba)
private theorem q579xRead40Ok : q579xRead40.Valid 14 Sample.v :=
  (Grid.verified512.1.pullFull 14 0x375badd6eb75bab06eb75badd6eb75ba)
private def q579xRead41 : Source := (Grid.page0.discount.pull 14 0x19cdd6eb75baf76eb75badd6eb75badd)
private theorem q579xRead41Ok : q579xRead41.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x19cdd6eb75baf76eb75badd6eb75badd)
def q579xInput : Cubes := ⟨⟨⟨packedWord(14,43,288246868826128384,0x30000000000480000000006000000000060000000000000000000078000000000f000000000180000000003c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(14,43,288248518093570048,0x30000000000480000000006000000000060000000000000000000078000000000f000000000180000000003c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(14,34,288230452018014060,0x20c49ba5e00000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(14,34,288230460814107082,0x83126e97e0c49ba5f83126e97e0c49ba5f83126e97e0c49ba5f0000000020c49ba5f83126e97e0c49ba5f83126e97e0c49ba5f83126e97e0c49ba5f),true⟩⟩,⟨⟨packedWord(14,48,288386081601093632,0x8c9d000000002edf000000002edf000000002edf000000002edf000000002edf000000002edf000000002edf00000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(14,48,288437616913678336,0xbb7c00000000bb7c00000000bb7c00000000bb7c00000000bb7c00000000bb7c00000000bb7c000000005dbe00000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(14,39,288230925907525632,0x4000000000800000000100000000020000000004000000000800000000100000000020000000004000000000800000000100000000020000000004000000000),true⟩,⟨packedWord(14,0,288231475663339520,0x0),true⟩⟩⟩
def q579xLeaf : LeafData := ⟨⟨⟨q579xRead2,q579xRead4⟩,⟨⟨packedWord(14,33,288230415343288320,0x120000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨q579xRead5,q579xRead6⟩⟩,⟨⟨packedWord(14,36,288231731213893632,0xca0000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨q579xRead7,q579xRead8⟩⟩,⟨packedWord(14,41,288243311582626750,0x9c748f2859800000000000000000000000000000000000000000000000000000000000000000000000),packedWord(14,41,288244655523501170,0x302f06fc92b817837e495c0bc1bf24ae05e0df925702f06fc92a0000000000c0bc1bf24ae05e0df925702f06fc92b817837e495c0bc1bf24ae05e0df925702f06fc92b817837e495)⟩,⟨q579xRead10,q579xRead12⟩,⟨⟨q579xRead14,⟨q579xRead16,q579xRead17⟩⟩,⟨q579xRead19,⟨q579xRead21,q579xRead22⟩⟩⟩,⟨q579xRead24,q579xRead26⟩,⟨q579xRead28,q579xRead30⟩,⟨⟨packedWord(14,17,288231475663339520,0x9006103cee63d80000),packedWord(14,40,288231475663339520,0x278ff900031aaad8003e67c30004fca553e19f719620160000000000)⟩,⟨packedWord(14,42,288236132556878227,0x2967596c0a4a59d65b0292967596c0a4a59d65b0292967596c0a4a59d65b02950847d361eca59d65b0292f8b54e3d14b6089b3dd024945fb2ef8000000000081da4081254a59d65b029),packedWord(14,43,288238447122751673,0x33db161159ff25b97e784ae42c05ccd4dc380a3fea7b5cd315cd61da540f73d3ee4dd394b485c9ac90eccf4048702daf7009079137840112e79427c0000000000392fe28c07df228b09d781)⟩,⟨packedWord(14,32,288230379491153082,0xd93c00a1db61e3e307ecc2046a3d4676122cc2a1698c03f00000000212a154a94a7587f94a7587f94a7587f94a7587f94a7587f94a7587f),packedWord(14,32,288230380047559173,0x737d4335737d4335737d4335737d4335737d4335737d4335737d4335e6922342e6922342e6922342e6922342e6922342e6922342)⟩,⟨packedWord(14,40,288230376151711744,0xf702ac83ecf70418ce0ff720b2f7f7f9678930c100000000000000000000),true⟩,⟨packedWord(14,41,288234750501744441,0xb708b021d6444626373716071bf3af04ae8c13354890572d84186cb9b99532b844c54474d39cdffbb869ce6ffddc34e737feee1a739bff770d39cdffbb869ce6ffddc),true⟩⟩⟩,⟨⟨q579xRead32,none⟩,⟨⟨q579xRead34,q579xRead36⟩,⟨q579xRead38,q579xRead39⟩,q579xRead40,q579xRead41,⟨packedWord(14,17,288231475663339561,0x122031807379050249fe000000000024400000091018c039bc828124ff),packedWord(14,19,288231475663339708,0x14380dde0815e491ba908e800000000000a1c00000028701bbc102bc92375211d)⟩,⟨packedWord(14,26,288233595861708542,0xaf6fceeb61fa9a5a0fd6144c640000002bf929dafe4a76bdbf3bafe4a76bdbf3bad87ea69683f58513190000000),packedWord(14,26,288233595863594211,0xaf6fdc6b61fdea5a10a2144c8d0000002bf92d4afe4b52bdbf71afe4b52bdbf71ad87f7a9684288513234000000)⟩,⟨packedWord(14,24,288233595896593405,0xab466ca972f9a1d35e823799000000abb681abb681ab466cabb681ab466ca972f9a1d35e823799000000),packedWord(14,24,288233595898479115,0xab4679a97306a1d36b8237a3000000abb68eabb68eab4679abb68eab4679a97306a1d36b8237a3000000)⟩⟩,⟨⟨packedWord(14,32,288230379491153082,0xd93c00a1db61e3e307ecc2046a3d4676122cc2a1698c03f00000000212a154a94a7587f94a7587f94a7587f94a7587f94a7587f94a7587f),packedWord(14,32,288230380047559173,0x737d4335737d4335737d4335737d4335737d4335737d4335737d4335e6922342e6922342e6922342e6922342e6922342e6922342),packedWord(14,32,288230379876014511,0x35f8debc433558c351c7412a61e4efc230bb0bd51f2dc21438783b14af15aa61af15aa61af15aa61af15aa61af15aa61af15aa61),packedWord(14,32,288230379876014512,0x35f8debc433558c351c7412a61e4efc230bb0bd51f2dc21438783b14af15aa61af15aa61af15aa61af15aa61af15aa61af15aa61)⟩,⟨packedWord(14,35,288230422412698959,0x5cdf261a98e5184ae507fbd692e8c9605367ba0e5e600000000000b7771302e6f930d622726de0c44e4dbc1889c9b783113936f0622726de0cf741cbcc),packedWord(14,36,288230429855499336,0x5c655e1ec5c655e1ec5c655e1ec5c655e1ec3ff82827f5c655e1ec5c655e1ecb434fecc5b434fecc5b434fecc5b434fecc5b434fecc5b434fecc5),packedWord(14,35,288230427601429880,0x14b671c893cb1c0a1b08a7c544a778323ae8715ce9691c62373ae5a231075b58f9b25ceb1f364b9d63e6c973ac7cd92e758f9b25ceb1f364b9),packedWord(14,35,288230427601429881,0x14b671c893cb1c0a1b08a7c544a778323ae8715ce9691c62373ae5a231075b58f9b25ceb1f364b9d63e6c973ac7cd92e758f9b25ceb1f364b9)⟩,⟨packedWord(14,21,288231475661321459,0x3d6f03e7377ea148dfb05c00001ec6abf6355fade07d8d57eb781f39bbf50a46fd82e00000),packedWord(14,19,288231475662889233,0x36d4a6cb6ad0ec1559e800006ddfadbbf5b6a536efd6da94d96d5a1d82ab3d00000),packedWord(14,20,288231475662386258,0xe8278e6256dd24ab4cd200000e89a4e89a4e8278e89a4e8278e6256dd24ab4cd200000),packedWord(14,20,288231475662386259,0xe8278e6256dd24ab4cd200000e89a4e89a4e8278e89a4e8278e6256dd24ab4cd200000)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨packedWord(14,27,288231475588921972,0x235ccb3c5f2f84857beced64f96800000046ead8f8dd2a151afb86e377deec6d1f808c98c3b0fd7035cbd7128a83cce),packedWord(14,24,288231475649194327,0xd7099cd5715bcd17f9a7ade9000000d7b87bd7b87bd74db8d7bffcd76fc6d609dfcfc3ffb3a7bd35ac3f),packedWord(14,25,288231475630790270,0x3ddc897ea4516eaa7b85efd798000001f02e6cf811157bd00d3e0b2a9efac22f61c1c772f70f2ec47a608c75),packedWord(14,25,288231475630790271,0x3ddc897ea4516eaa7b85efd798000001f02e6cf811157bd00d3e0b2a9efac22f61c1c772f70f2ec47a608c75)⟩⟩,⟨packedWord(14,26,288233595861708542,0xaf6fceeb61fa9a5a0fd6144c640000002bf929dafe4a76bdbf3bafe4a76bdbf3bad87ea69683f58513190000000),packedWord(14,24,288233595898479115,0xab4679a97306a1d36b8237a3000000abb68eabb68eab4679abb68eab4679a97306a1d36b8237a3000000),packedWord(14,25,288233595885978172,0x2b61397574da7a3e228c1e38280000015bee94adf74a56c272eb7dd295b09cbaba6d3d1f11460f1c14000000),packedWord(14,25,288233595885978173,0x2b61397574da7a3e228c1e38280000015bee94adf74a56c272eb7dd295b09cbaba6d3d1f11460f1c14000000)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨⟨packedWord(14,41,288243311582626750,0x9c748f2859800000000000000000000000000000000000000000000000000000000000000000000000),packedWord(14,41,288244655523501170,0x302f06fc92b817837e495c0bc1bf24ae05e0df925702f06fc92a0000000000c0bc1bf24ae05e0df925702f06fc92b817837e495c0bc1bf24ae05e0df925702f06fc92b817837e495),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,⟨packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩,packedWord(14,0,288230376151711744,0x0),packedWord(14,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q579xLeafValid : q579xLeaf.Valid 14 := ⟨⟨⟨q579xRead2Ok,q579xRead4Ok⟩,⟨q579xRead5Ok,q579xRead6Ok⟩,⟨q579xRead7Ok,q579xRead8Ok⟩,⟨q579xRead10Ok,q579xRead12Ok⟩,⟨⟨q579xRead14Ok,⟨q579xRead16Ok,q579xRead17Ok⟩⟩,⟨q579xRead19Ok,⟨q579xRead21Ok,q579xRead22Ok⟩⟩⟩,⟨q579xRead24Ok,q579xRead26Ok⟩,⟨q579xRead28Ok,q579xRead30Ok⟩⟩,⟨⟨q579xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q579xRead34Ok,q579xRead36Ok⟩,⟨q579xRead38Ok,q579xRead39Ok⟩,q579xRead40Ok,q579xRead41Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q579xCheck : Wide.crossing q579xLeaf 14 pMidSeven .long q579xInput = true := by decide +kernel
theorem q579xDone  : Solved pMidSeven .long 1 14 q579xInput := Wide.crossing_correct q579xLeafValid q579xCheck
end FreeOrder.FullInfo.Packed.GenSevenLong
