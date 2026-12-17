import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page41
import FreeOrder.FullInfo.AuxGrid.Page46
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile63488
import FreeOrder.FullInfo.HighGrid.Tile68096
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile74240
import FreeOrder.FullInfo.HighGrid.Tile79360
import FreeOrder.FullInfo.HighGrid.Tile79872
import FreeOrder.FullInfo.HighGrid.Tile80384
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile86528
import FreeOrder.FullInfo.HighGrid.Tile92672
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page06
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
namespace FreeOrder.FullInfo.Packed.GenSixLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q843xRead1 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page67584.discount)
private theorem q843xRead1Ok : q843xRead1.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified67584.1)
private def q843xRead2 : Source := (q843xRead1.block 10 0x600080006000600040004000200020000000000)
private theorem q843xRead2Ok : q843xRead2.Valid 10 Sample.v := (q843xRead1Ok.block (m:=10) (code:=0x600080006000600040004000200020000000000) (by decide +kernel))
private def q843xRead3 : Source := (((Grid.page79872.discount.append 512 Grid.page86016.discount).append 1024 (Grid.page92160.discount.append 512 Grid.page98304.discount)).append 2048 Grid.page73728.discount)
private theorem q843xRead3Ok : q843xRead3.Valid 2560 Sample.v := (((Grid.verified79872.1.append Grid.verified86016.1).append (Grid.verified92160.1.append Grid.verified98304.1)).append Grid.verified73728.1)
private def q843xRead4 : Source := (q843xRead3.block 10 0x600080006000600040004000200020000000000)
private theorem q843xRead4Ok : q843xRead4.Valid 10 Sample.v := (q843xRead3Ok.block (m:=10) (code:=0x600080006000600040004000200020000000000) (by decide +kernel))
private def q843xRead5 : Source := (Grid.page0.discount.pull 10 0xe673399cce673419cd0673)
private theorem q843xRead5Ok : q843xRead5.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0xe673399cce673419cd0673)
private def q843xRead6 : Source := (Grid.page0.discount.pull 10 0xe8743a1d0e874421d10874)
private theorem q843xRead6Ok : q843xRead6.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0xe8743a1d0e874421d10874)
private def q843xRead7 : Source := (((Grid.page5632.discount.slice 62 1).append 1 (Grid.page5120.discount.slice 355 1)).append 2 ((Grid.page5632.discount.slice 62 1).append 1 (Grid.page5120.discount.pull 7 0x58ec763b1d8ec763)))
private theorem q843xRead7Ok : q843xRead7.Valid 10 Sample.v :=
  (((Grid.verified5632.1.slice (i:=62) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=355) (m:=1) (by decide +kernel))).append ((Grid.verified5632.1.slice (i:=62) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.pullFull 7 0x58ec763b1d8ec763)))
private def q843xRead8 : Source := (((Grid.page5632.discount.slice 63 1).append 1 (Grid.page5120.discount.slice 356 1)).append 2 ((Grid.page5632.discount.slice 63 1).append 1 (Grid.page5120.discount.pull 7 0x592c964b2592c964)))
private theorem q843xRead8Ok : q843xRead8.Valid 10 Sample.v :=
  (((Grid.verified5632.1.slice (i:=63) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=356) (m:=1) (by decide +kernel))).append ((Grid.verified5632.1.slice (i:=63) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.pullFull 7 0x592c964b2592c964)))
private def q843xRead9 : Source := ((Grid.page0.discount.append 512 Grid.page6144.discount).append 1024 Grid.page12288.discount)
private theorem q843xRead9Ok : q843xRead9.Valid 1536 Sample.v := ((Grid.verified0.1.append Grid.verified6144.1).append Grid.verified12288.1)
private def q843xRead10 : Source := (q843xRead9.block 10 0x46b0000026b0000000000000000)
private theorem q843xRead10Ok : q843xRead10.Valid 10 Sample.v := (q843xRead9Ok.block (m:=10) (code:=0x46b0000026b0000000000000000) (by decide +kernel))
private def q843xRead11 : Source := ((((Grid.page37376.discount.append 512 Grid.page31744.discount).append 1024 (Grid.page43520.discount.append 512 Grid.page37888.discount)).append 2048 ((Grid.page49664.discount.append 512 Grid.page28160.discount).append 1024 (Grid.page55808.discount.append 512 Grid.page34304.discount))).append 4096 (Grid.page31232.discount.append 512 Grid.page13312.discount))
private theorem q843xRead11Ok : q843xRead11.Valid 5120 Sample.v := ((((Grid.verified37376.1.append Grid.verified31744.1).append (Grid.verified43520.1.append Grid.verified37888.1)).append ((Grid.verified49664.1.append Grid.verified28160.1).append (Grid.verified55808.1.append Grid.verified34304.1))).append (Grid.verified31232.1.append Grid.verified13312.1))
private def q843xRead12 : Source := (q843xRead11.block 10 0x132510220fa40c220ba408220706042203060022)
private theorem q843xRead12Ok : q843xRead12.Valid 10 Sample.v := (q843xRead11Ok.block (m:=10) (code:=0x132510220fa40c220ba408220706042203060022) (by decide +kernel))
private def q843xRead13 : Source := ((Grid.aux42240.phi.append 256 Grid.aux47616.phi).append 512 (Grid.aux63488.phi.append 256 Grid.aux84480.phi))
private theorem q843xRead13Ok : q843xRead13.Valid 1024 Sample.phi := ((Grid.certified42240.phi.append Grid.certified47616.phi).append (Grid.certified63488.phi.append Grid.certified84480.phi))
private def q843xRead14 : Source := (q843xRead13.block 10 0x3da00dd025b00dd025b00dd01f900dd01f900dd)
private theorem q843xRead14Ok : q843xRead14.Valid 10 Sample.phi := (q843xRead13Ok.block (m:=10) (code:=0x3da00dd025b00dd025b00dd01f900dd01f900dd) (by decide +kernel))
private def q843xRead15 : Source := ((Grid.aux42240.dphi.append 256 Grid.aux47616.dphi).append 512 (Grid.aux63488.dphi.append 256 Grid.aux84480.dphi))
private theorem q843xRead15Ok : q843xRead15.Valid 1024 Sample.dphi := ((Grid.certified42240.dphi.append Grid.certified47616.dphi).append (Grid.certified63488.dphi.append Grid.certified84480.dphi))
private def q843xRead16 : Source := (q843xRead15.block 10 0x3da00dd025b00dd025b00dd01f900dd01f900dd)
private theorem q843xRead16Ok : q843xRead16.Valid 10 Sample.dphi := (q843xRead15Ok.block (m:=10) (code:=0x3da00dd025b00dd025b00dd01f900dd01f900dd) (by decide +kernel))
private def q843xRead17 : Source := (q843xRead15.block 10 0x3db00de025c00de025c00de01fa00de01fa00de)
private theorem q843xRead17Ok : q843xRead17.Valid 10 Sample.dphi := (q843xRead15Ok.block (m:=10) (code:=0x3db00de025c00de025c00de01fa00de01fa00de) (by decide +kernel))
private def q843xRead18 : Source := (((Grid.aux73984.phi.append 256 Grid.aux74240.phi).append 512 (Grid.aux80128.phi.append 256 Grid.aux80384.phi)).append 1024 ((Grid.aux79616.phi.append 256 Grid.aux86528.phi).append 512 (Grid.aux92672.phi.append 256 Grid.aux68096.phi)))
private theorem q843xRead18Ok : q843xRead18.Valid 2048 Sample.phi := (((Grid.certified73984.phi.append Grid.certified74240.phi).append (Grid.certified80128.phi.append Grid.certified80384.phi)).append ((Grid.certified79616.phi.append Grid.certified86528.phi).append (Grid.certified92672.phi.append Grid.certified68096.phi)))
private def q843xRead19 : Source := (q843xRead18.block 10 0x69d079d069d0494059d0494039d02c2019d00c2)
private theorem q843xRead19Ok : q843xRead19.Valid 10 Sample.phi := (q843xRead18Ok.block (m:=10) (code:=0x69d079d069d0494059d0494039d02c2019d00c2) (by decide +kernel))
private def q843xRead20 : Source := (((Grid.aux73984.dphi.append 256 Grid.aux74240.dphi).append 512 (Grid.aux80128.dphi.append 256 Grid.aux80384.dphi)).append 1024 ((Grid.aux79616.dphi.append 256 Grid.aux86528.dphi).append 512 (Grid.aux92672.dphi.append 256 Grid.aux68096.dphi)))
private theorem q843xRead20Ok : q843xRead20.Valid 2048 Sample.dphi := (((Grid.certified73984.dphi.append Grid.certified74240.dphi).append (Grid.certified80128.dphi.append Grid.certified80384.dphi)).append ((Grid.certified79616.dphi.append Grid.certified86528.dphi).append (Grid.certified92672.dphi.append Grid.certified68096.dphi)))
private def q843xRead21 : Source := (q843xRead20.block 10 0x69d079d069d0494059d0494039d02c2019d00c2)
private theorem q843xRead21Ok : q843xRead21.Valid 10 Sample.dphi := (q843xRead20Ok.block (m:=10) (code:=0x69d079d069d0494059d0494039d02c2019d00c2) (by decide +kernel))
private def q843xRead22 : Source := (q843xRead20.block 10 0x69e079e069e0495059e0495039e02c3019e00c3)
private theorem q843xRead22Ok : q843xRead22.Valid 10 Sample.dphi := (q843xRead20Ok.block (m:=10) (code:=0x69e079e069e0495059e0495039e02c3019e00c3) (by decide +kernel))
private def q843xRead23 : Source := ((Grid.aux42240.sinc.append 256 Grid.aux47616.sinc).append 512 (Grid.aux63488.sinc.append 256 Grid.aux84480.sinc))
private theorem q843xRead23Ok : q843xRead23.Valid 1024 Sample.sinc := ((Grid.certified42240.sinc.append Grid.certified47616.sinc).append (Grid.certified63488.sinc.append Grid.certified84480.sinc))
private def q843xRead24 : Source := (q843xRead23.block 10 0x3da00dd025b00dd025b00dd01f900dd01f900dd)
private theorem q843xRead24Ok : q843xRead24.Valid 10 Sample.sinc := (q843xRead23Ok.block (m:=10) (code:=0x3da00dd025b00dd025b00dd01f900dd01f900dd) (by decide +kernel))
private def q843xRead25 : Source := (((Grid.aux73984.sinc.append 256 Grid.aux74240.sinc).append 512 (Grid.aux80128.sinc.append 256 Grid.aux80384.sinc)).append 1024 ((Grid.aux79616.sinc.append 256 Grid.aux86528.sinc).append 512 (Grid.aux92672.sinc.append 256 Grid.aux68096.sinc)))
private theorem q843xRead25Ok : q843xRead25.Valid 2048 Sample.sinc := (((Grid.certified73984.sinc.append Grid.certified74240.sinc).append (Grid.certified80128.sinc.append Grid.certified80384.sinc)).append ((Grid.certified79616.sinc.append Grid.certified86528.sinc).append (Grid.certified92672.sinc.append Grid.certified68096.sinc)))
private def q843xRead26 : Source := (q843xRead25.block 10 0x69e079e069e0495059e0495039e02c3019e00c3)
private theorem q843xRead26Ok : q843xRead26.Valid 10 Sample.sinc := (q843xRead25Ok.block (m:=10) (code:=0x69e079e069e0495059e0495039e02c3019e00c3) (by decide +kernel))
private def q843xRead27 : Source := ((Grid.aux42240.th.append 256 Grid.aux47616.th).append 512 (Grid.aux63488.th.append 256 Grid.aux84480.th))
private theorem q843xRead27Ok : q843xRead27.Valid 1024 Sample.th := ((Grid.certified42240.th.append Grid.certified47616.th).append (Grid.certified63488.th.append Grid.certified84480.th))
private def q843xRead28 : Source := (q843xRead27.block 10 0x3da00dd025b00dd025b00dd01f900dd01f900dd)
private theorem q843xRead28Ok : q843xRead28.Valid 10 Sample.th := (q843xRead27Ok.block (m:=10) (code:=0x3da00dd025b00dd025b00dd01f900dd01f900dd) (by decide +kernel))
private def q843xRead29 : Source := (((Grid.aux73984.th.append 256 Grid.aux74240.th).append 512 (Grid.aux80128.th.append 256 Grid.aux80384.th)).append 1024 ((Grid.aux79616.th.append 256 Grid.aux86528.th).append 512 (Grid.aux92672.th.append 256 Grid.aux68096.th)))
private theorem q843xRead29Ok : q843xRead29.Valid 2048 Sample.th := (((Grid.certified73984.th.append Grid.certified74240.th).append (Grid.certified80128.th.append Grid.certified80384.th)).append ((Grid.certified79616.th.append Grid.certified86528.th).append (Grid.certified92672.th.append Grid.certified68096.th)))
private def q843xRead30 : Source := (q843xRead29.block 10 0x69e079e069e0495059e0495039e02c3019e00c3)
private theorem q843xRead30Ok : q843xRead30.Valid 10 Sample.th := (q843xRead29Ok.block (m:=10) (code:=0x69e079e069e0495059e0495039e02c3019e00c3) (by decide +kernel))
private def q843xRead31 : Source := (((Grid.page76800.discount.append 512 Grid.page82944.discount).append 1024 (Grid.page89088.discount.append 512 Grid.page95232.discount)).append 2048 Grid.page70656.discount)
private theorem q843xRead31Ok : q843xRead31.Valid 2560 Sample.v := (((Grid.verified76800.1.append Grid.verified82944.1).append (Grid.verified89088.1.append Grid.verified95232.1)).append Grid.verified70656.1)
private def q843xRead32 : Source := (q843xRead31.block 10 0x600080006000600040004000200020000000000)
private theorem q843xRead32Ok : q843xRead32.Valid 10 Sample.v := (q843xRead31Ok.block (m:=10) (code:=0x600080006000600040004000200020000000000) (by decide +kernel))
private def q843xRead33 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page67584.price)
private theorem q843xRead33Ok : q843xRead33.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified67584.2)
private def q843xRead34 : Source := (q843xRead33.block 10 0x600080006000600040004000200020000000000)
private theorem q843xRead34Ok : q843xRead34.Valid 10 Sample.U := (q843xRead33Ok.block (m:=10) (code:=0x600080006000600040004000200020000000000) (by decide +kernel))
private def q843xRead35 : Source := (((Grid.page79872.price.append 512 Grid.page86016.price).append 1024 (Grid.page92160.price.append 512 Grid.page98304.price)).append 2048 Grid.page73728.price)
private theorem q843xRead35Ok : q843xRead35.Valid 2560 Sample.U := (((Grid.verified79872.2.append Grid.verified86016.2).append (Grid.verified92160.2.append Grid.verified98304.2)).append Grid.verified73728.2)
private def q843xRead36 : Source := (q843xRead35.block 10 0x601080106010601040104010201020100010001)
private theorem q843xRead36Ok : q843xRead36.Valid 10 Sample.U := (q843xRead35Ok.block (m:=10) (code:=0x601080106010601040104010201020100010001) (by decide +kernel))
private def q843xRead37 : Source := (((Grid.page76800.price.append 512 Grid.page82944.price).append 1024 (Grid.page89088.price.append 512 Grid.page95232.price)).append 2048 Grid.page70656.price)
private theorem q843xRead37Ok : q843xRead37.Valid 2560 Sample.U := (((Grid.verified76800.2.append Grid.verified82944.2).append (Grid.verified89088.2.append Grid.verified95232.2)).append Grid.verified70656.2)
private def q843xRead38 : Source := (q843xRead37.block 10 0x600080006000600040004000200020000000000)
private theorem q843xRead38Ok : q843xRead38.Valid 10 Sample.U := (q843xRead37Ok.block (m:=10) (code:=0x600080006000600040004000200020000000000) (by decide +kernel))
private def q843xRead39 : Source := (q843xRead37.block 10 0x601080106010601040104010201020100010001)
private theorem q843xRead39Ok : q843xRead39.Valid 10 Sample.U := (q843xRead37Ok.block (m:=10) (code:=0x601080106010601040104010201020100010001) (by decide +kernel))
private def q843xRead40 : Source := (Grid.page512.discount.pull 10 0x20d068341a0d06832e20cb8)
private theorem q843xRead40Ok : q843xRead40.Valid 10 Sample.v :=
  (Grid.verified512.1.pullFull 10 0x20d068341a0d06832e20cb8)
private def q843xRead41 : Source := (Grid.page0.discount.pull 10 0x12cb0582c160b063ac18eb0)
private theorem q843xRead41Ok : q843xRead41.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x12cb0582c160b063ac18eb0)
def q843xInput : Cubes := ⟨⟨⟨packedWord(10,43,288248518093570048,0x3000000000000000000000c00000000018000000000240000000004800000000060000000000c0000000000c00000000018000000000),true⟩,⟨packedWord(10,43,288250167361011712,0x3000000000000000000000c00000000018000000000240000000004800000000060000000000c0000000000c00000000018000000000),true⟩⟩,⟨⟨packedWord(10,33,288230436624851271,0xe56041898000000039581062600000000),true⟩,⟨packedWord(10,33,288230444321432666,0x395810627cac08313e5604189f2b020c4f95810627cac08313e56041898000000039581062600000000),true⟩⟩,⟨⟨packedWord(10,48,288437616913678336,0xbb7c000000000000000000005dbe000000000000000000005dbe00000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(10,49,288540687538847744,0x3a96c000000005dbe000000002edf000000000000000000000bb7c000000000000000000002edf00000000176f800000000bb7c000000005dbe00000000),true⟩⟩,⟨⟨packedWord(10,40,288230376151711744,0xc000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000c000000000),true⟩,⟨packedWord(10,0,288231475663339520,0x0),true⟩⟩⟩
def q843xLeaf : LeafData := ⟨⟨⟨q843xRead2,q843xRead4⟩,⟨⟨packedWord(10,33,288230407021789184,0x800000000000000020000000000000000),true⟩,⟨q843xRead5,q843xRead6⟩⟩,⟨⟨packedWord(10,36,288231845835833344,0xdb0000000000000000db0000000),true⟩,⟨q843xRead7,q843xRead8⟩⟩,⟨packedWord(10,41,288246311102838836,0x68b8ca061b40000000001a2e328186d),packedWord(10,42,288248110210224290,0x8360d8363e60d8360d8f98360d8363e60d8360d8f98360d8363e60d8360d8f9000000000020d8360d8f9000000000020d8360d8f9)⟩,⟨q843xRead10,q843xRead12⟩,⟨⟨q843xRead14,⟨q843xRead16,q843xRead17⟩⟩,⟨q843xRead19,⟨q843xRead21,q843xRead22⟩⟩⟩,⟨q843xRead24,q843xRead26⟩,⟨q843xRead28,q843xRead30⟩,⟨⟨packedWord(10,5,288231475663339520,0x41f00000),packedWord(10,36,288231475663339520,0x9a7753bc000000000cb0ac4ba3000000000000000000000000000000000000)⟩,⟨packedWord(10,42,288236934626463668,0x5203bf8b0c5480efe2c315203bf8b0c50a3e3991a45203bf8b0c400000000005203bf8b0c6198092385b5203bf8b0c6198092385b),packedWord(10,44,288240392121532418,0x87062e3e3f791044d650e79118d697ca701ac986c1f490e2f1a0bbf00000000000704a2a54659912689950dd7035703191191204a2b6a3)⟩,⟨packedWord(10,31,288230378820037154,0x39447bf51e89195924a9ff887a24656492a7fe25f30e3a0630f5032054900827fd4f6a),packedWord(10,32,288230379076187855,0xad63366b39e5f336ad63366b39e5f336ad63366bad63366bad63366bad63366bad63366b)⟩,⟨packedWord(10,40,288230376151711744,0xf9274eec170000000000fef435fd320000000000000000000000000000000000000000),true⟩,⟨packedWord(10,41,288235284368535518,0xf122c7be0e3a8ffbf444303ae6f4910ea3fefd110c0eb9bd2445f6e2ee48659a0fc2c0a915f7c16afd2bf459d088),true⟩⟩⟩,⟨⟨q843xRead32,none⟩,⟨⟨q843xRead34,q843xRead36⟩,⟨q843xRead38,q843xRead39⟩,q843xRead40,q843xRead41,⟨packedWord(10,15,288231475663339561,0x414000000000048809106300c607378e6f),packedWord(10,17,288231475663339708,0x1246e000000000050e028706ef03778815e40af)⟩,⟨packedWord(10,24,288233595896593250,0xab4639000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791),packedWord(10,24,288233595898478960,0xab4647000000ab4647ab4647a972e4a972e4a1d351a1d35182379b82379b)⟩,⟨packedWord(10,22,288233595905127318,0xa5fba000000a5fba297ee8a43b4e90ed39ced8273b607e6f15f9bc5),packedWord(10,22,288233595907013038,0xa5fbac00000a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc8)⟩⟩,⟨⟨packedWord(10,31,288230378820037154,0x39447bf51e89195924a9ff887a24656492a7fe25f30e3a0630f5032054900827fd4f6a),packedWord(10,32,288230379076187855,0xad63366b39e5f336ad63366b39e5f336ad63366bad63366bad63366bad63366bad63366b),packedWord(10,31,288230378942246644,0x645fa63d419e8625c081973d067a189702065cfb9c99f1b28a1f8bb4f5cd7ed6d3699d),packedWord(10,31,288230378942246645,0x645fa63d419e8625c081973d067a189702065cfb9c99f1b28a1f8bb4f5cd7ed6d3699d)⟩,⟨packedWord(10,34,288230422616500264,0x3acc4b7c1000000001af7a5c1e2edc1b161af7a5c1e6485dced19a51caf2a2964091293ea7f77),packedWord(10,36,288230426871213679,0xab6869b9e3af5c87c7ab6869b9e3af5c87c7ab6869b9e85ee1102bab6869b9e85ee1102bab6869b9e),packedWord(10,35,288230424650721619,0x479ed12081562ac2e34819e0968558ab0b8d2067825a692e63334f45ea448dfce88264c909e11eb),packedWord(10,35,288230424650721620,0x479ed12081562ac2e34819e0968558ab0b8d2067825a692e63334f45ea448dfce88264c909e11eb)⟩,⟨packedWord(10,19,288231475662889226,0x36d4a00000db529b6a5365b56cb6ad0ec1a1d82ab3d5567a),packedWord(10,17,288231475663239051,0x30f000000c3c061e030835841aba785d3c261cd30e6),packedWord(10,18,288231475663126820,0xcf3480000cf34b3cd2cd69b35a6c56131584a15e28578),packedWord(10,18,288231475663126821,0xcf3480000cf34b3cd2cd69b35a6c56131584a15e28578)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨packedWord(10,25,288231475640602421,0x2b38796000000acef145688a8aac4feb57595aa46d9251a706a202abf06cdfe),packedWord(10,22,288231475660183360,0xbfb22c00000bfee3b00a92bd6ecef9fcfb70dcadc37295a84256a10),packedWord(10,24,288231475654628567,0x84368e000000844b3e8474fd82f1f28381db7e1d187d955f67dd4865ac45),packedWord(10,24,288231475654628568,0x84368e000000844b3e8474fd82f1f28381db7e1d187d955f67dd4865ac45)⟩⟩,⟨packedWord(10,24,288233595896593250,0xab4639000000ab4639ab4639a972d7a972d7a1d345a1d345823791823791),packedWord(10,22,288233595907013038,0xa5fbac00000a5fbae97eeba43b5a90ed69ced8e73b637e6f21f9bc8),packedWord(10,23,288233595903250502,0x2a3045000000a8c11551822a9bde0d37bc19f7f3b3efe7601b23c03647),packedWord(10,23,288233595903250503,0x2a3045000000a8c11551822a9bde0d37bc19f7f3b3efe7601b23c03647)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨⟨packedWord(10,41,288246311102838836,0x68b8ca061b40000000001a2e328186d),packedWord(10,42,288248110210224290,0x8360d8363e60d8360d8f98360d8363e60d8360d8f98360d8363e60d8360d8f9000000000020d8360d8f9000000000020d8360d8f9),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q843xLeafValid : q843xLeaf.Valid 10 := ⟨⟨⟨q843xRead2Ok,q843xRead4Ok⟩,⟨q843xRead5Ok,q843xRead6Ok⟩,⟨q843xRead7Ok,q843xRead8Ok⟩,⟨q843xRead10Ok,q843xRead12Ok⟩,⟨⟨q843xRead14Ok,⟨q843xRead16Ok,q843xRead17Ok⟩⟩,⟨q843xRead19Ok,⟨q843xRead21Ok,q843xRead22Ok⟩⟩⟩,⟨q843xRead24Ok,q843xRead26Ok⟩,⟨q843xRead28Ok,q843xRead30Ok⟩⟩,⟨⟨q843xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q843xRead34Ok,q843xRead36Ok⟩,⟨q843xRead38Ok,q843xRead39Ok⟩,q843xRead40Ok,q843xRead41Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q843xCheck : Wide.crossing q843xLeaf 10 pMidSix .long q843xInput = true := by decide +kernel
theorem q843xDone  : Solved pMidSix .long 1 10 q843xInput := Wide.crossing_correct q843xLeafValid q843xCheck
end FreeOrder.FullInfo.Packed.GenSixLong
