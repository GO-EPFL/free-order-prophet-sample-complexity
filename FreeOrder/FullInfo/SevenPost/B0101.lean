import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q101xRead1 : Source := (((Grid.page13824.discount.pull 2 0x0).append 2 (Grid.page14336.discount.slice 256 1)).append 3 (Grid.page15360.discount.pull 2 0x0))
private theorem q101xRead1Ok : q101xRead1.Valid 5 Sample.v :=
  (((Grid.verified13824.1.pullFull 2 0x0).append (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified15360.1.pullFull 2 0x0))
private def q101xRead2 : Source := (((Grid.page15360.discount.slice 0 1).append 1 (Grid.page14336.discount.slice 256 1)).append 2 ((Grid.page15360.discount.slice 0 1).append 1 (Grid.page15872.discount.pull 2 0x20100)))
private theorem q101xRead2Ok : q101xRead2.Valid 5 Sample.v :=
  (((Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel))).append ((Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified15872.1.pullFull 2 0x20100)))
private def q101xRead3 : Source := (Grid.page0.discount.pull 5 0x9148a411e8f)
private theorem q101xRead3Ok : q101xRead3.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x9148a411e8f)
private def q101xRead4 : Source := (Grid.page0.discount.pull 5 0x92492452090)
private theorem q101xRead4Ok : q101xRead4.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x92492452090)
private def q101xRead5 : Source := (Grid.page4608.discount.pull 5 0x1abd5e97399c)
private theorem q101xRead5Ok : q101xRead5.Valid 5 Sample.v :=
  (Grid.verified4608.1.pullFull 5 0x1abd5e97399c)
private def q101xRead6 : Source := (Grid.page4608.discount.pull 5 0x1acd669b3b9d)
private theorem q101xRead6Ok : q101xRead6.Valid 5 Sample.v :=
  (Grid.verified4608.1.pullFull 5 0x1acd669b3b9d)
private def q101xRead7 : Source := ((Grid.page12800.discount.append 512 Grid.page12288.discount).append 1024 (Grid.page13824.discount.append 512 Grid.page13312.discount))
private theorem q101xRead7Ok : q101xRead7.Valid 2048 Sample.v := ((Grid.verified12800.1.append Grid.verified12288.1).append (Grid.verified13824.1.append Grid.verified13312.1))
private def q101xRead8 : Source := (q101xRead7.block 5 0x6a904a701a702a700a5)
private theorem q101xRead8Ok : q101xRead8.Valid 5 Sample.v := (q101xRead7Ok.block (m:=5) (code:=0x6a904a701a702a700a5) (by decide +kernel))
private def q101xRead9 : Source := ((Grid.page14848.discount.append 512 Grid.page13824.discount).append 1024 (Grid.page14336.discount.append 512 Grid.page15360.discount))
private theorem q101xRead9Ok : q101xRead9.Valid 2048 Sample.v := ((Grid.verified14848.1.append Grid.verified13824.1).append (Grid.verified14336.1.append Grid.verified15360.1))
private def q101xRead10 : Source := (q101xRead9.block 5 0xa90647054702470016)
private theorem q101xRead10Ok : q101xRead10.Valid 5 Sample.v := (q101xRead9Ok.block (m:=5) (code:=0xa90647054702470016) (by decide +kernel))
private def q101xRead11 : Source := (((Grid.aux256.phi.slice 233 1).append 1 (Grid.aux512.phi.pull 3 0x2e170b8)).append 4 (Grid.aux1024.phi.slice 86 1))
private theorem q101xRead11Ok : q101xRead11.Valid 5 Sample.phi :=
  (((Grid.certified256.phi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 3 0x2e170b8 (by decide +kernel))).append (Grid.certified1024.phi.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead12 : Source := (((Grid.aux256.dphi.slice 233 1).append 1 (Grid.aux512.dphi.pull 3 0x2e170b8)).append 4 (Grid.aux1024.dphi.slice 86 1))
private theorem q101xRead12Ok : q101xRead12.Valid 5 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0x2e170b8 (by decide +kernel))).append (Grid.certified1024.dphi.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead13 : Source := (((Grid.aux256.dphi.slice 234 1).append 1 (Grid.aux512.dphi.pull 3 0x2e572b9)).append 4 (Grid.aux1024.dphi.slice 87 1))
private theorem q101xRead13Ok : q101xRead13.Valid 5 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=234) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0x2e572b9 (by decide +kernel))).append (Grid.certified1024.dphi.slice (i:=87) (m:=1) (by decide +kernel)))
private def q101xRead14 : Source := (((Grid.aux768.phi.slice 90 1).append 1 (Grid.aux1280.phi.pull 3 0x160b058)).append 4 (Grid.aux1792.phi.slice 86 1))
private theorem q101xRead14Ok : q101xRead14.Valid 5 Sample.phi :=
  (((Grid.certified768.phi.slice (i:=90) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.short 3 0x160b058 (by decide +kernel))).append (Grid.certified1792.phi.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead15 : Source := (((Grid.aux768.dphi.slice 90 1).append 1 (Grid.aux1280.dphi.pull 3 0x160b058)).append 4 (Grid.aux1792.dphi.slice 86 1))
private theorem q101xRead15Ok : q101xRead15.Valid 5 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=90) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.short 3 0x160b058 (by decide +kernel))).append (Grid.certified1792.dphi.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead16 : Source := (((Grid.aux768.dphi.slice 91 1).append 1 (Grid.aux1280.dphi.pull 3 0x164b259)).append 4 (Grid.aux1792.dphi.slice 87 1))
private theorem q101xRead16Ok : q101xRead16.Valid 5 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.short 3 0x164b259 (by decide +kernel))).append (Grid.certified1792.dphi.slice (i:=87) (m:=1) (by decide +kernel)))
private def q101xRead17 : Source := (((Grid.aux256.sinc.slice 233 1).append 1 (Grid.aux512.sinc.pull 3 0x2e170b8)).append 4 (Grid.aux1024.sinc.slice 86 1))
private theorem q101xRead17Ok : q101xRead17.Valid 5 Sample.sinc :=
  (((Grid.certified256.sinc.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 3 0x2e170b8 (by decide +kernel))).append (Grid.certified1024.sinc.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead18 : Source := (((Grid.aux768.sinc.slice 91 1).append 1 (Grid.aux1280.sinc.pull 3 0x164b259)).append 4 (Grid.aux1792.sinc.slice 87 1))
private theorem q101xRead18Ok : q101xRead18.Valid 5 Sample.sinc :=
  (((Grid.certified768.sinc.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.short 3 0x164b259 (by decide +kernel))).append (Grid.certified1792.sinc.slice (i:=87) (m:=1) (by decide +kernel)))
private def q101xRead19 : Source := (((Grid.aux256.th.slice 233 1).append 1 (Grid.aux512.th.pull 3 0x2e170b8)).append 4 (Grid.aux1024.th.slice 86 1))
private theorem q101xRead19Ok : q101xRead19.Valid 5 Sample.th :=
  (((Grid.certified256.th.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 3 0x2e170b8 (by decide +kernel))).append (Grid.certified1024.th.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead20 : Source := (((Grid.aux768.th.slice 91 1).append 1 (Grid.aux1280.th.pull 3 0x164b259)).append 4 (Grid.aux1792.th.slice 87 1))
private theorem q101xRead20Ok : q101xRead20.Valid 5 Sample.th :=
  (((Grid.certified768.th.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.short 3 0x164b259 (by decide +kernel))).append (Grid.certified1792.th.slice (i:=87) (m:=1) (by decide +kernel)))
private def q101xRead21 : Source := (((Grid.page14336.discount.slice 256 1).append 1 (Grid.page13824.discount.slice 384 1)).append 2 ((Grid.page14848.discount.slice 128 1).append 1 (Grid.page15360.discount.pull 2 0x30180)))
private theorem q101xRead21Ok : q101xRead21.Valid 5 Sample.v :=
  (((Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified13824.1.slice (i:=384) (m:=1) (by decide +kernel))).append ((Grid.verified14848.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.pullFull 2 0x30180)))
private def q101xRead22 : Source := (((Grid.aux512.phi.slice 149 1).append 1 (Grid.aux768.phi.pull 3 0x3c1e0f0)).append 4 (Grid.aux1280.phi.slice 190 1))
private theorem q101xRead22Ok : q101xRead22.Valid 5 Sample.phi :=
  (((Grid.certified512.phi.slice (i:=149) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.short 3 0x3c1e0f0 (by decide +kernel))).append (Grid.certified1280.phi.slice (i:=190) (m:=1) (by decide +kernel)))
private def q101xRead23 : Source := (((Grid.aux512.dphi.slice 149 1).append 1 (Grid.aux768.dphi.pull 3 0x3c1e0f0)).append 4 (Grid.aux1280.dphi.slice 190 1))
private theorem q101xRead23Ok : q101xRead23.Valid 5 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=149) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.short 3 0x3c1e0f0 (by decide +kernel))).append (Grid.certified1280.dphi.slice (i:=190) (m:=1) (by decide +kernel)))
private def q101xRead24 : Source := (((Grid.aux512.dphi.slice 150 1).append 1 (Grid.aux768.dphi.pull 3 0x3c5e2f1)).append 4 (Grid.aux1280.dphi.slice 191 1))
private theorem q101xRead24Ok : q101xRead24.Valid 5 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.short 3 0x3c5e2f1 (by decide +kernel))).append (Grid.certified1280.dphi.slice (i:=191) (m:=1) (by decide +kernel)))
private def q101xRead25 : Source := (((Grid.page13824.price.pull 2 0x0).append 2 (Grid.page14336.price.slice 256 1)).append 3 (Grid.page15360.price.pull 2 0x0))
private theorem q101xRead25Ok : q101xRead25.Valid 5 Sample.U :=
  (((Grid.verified13824.2.pullFull 2 0x0).append (Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified15360.2.pullFull 2 0x0))
private def q101xRead26 : Source := (((Grid.page15360.price.slice 1 1).append 1 (Grid.page14336.price.slice 257 1)).append 2 ((Grid.page15360.price.slice 1 1).append 1 (Grid.page15872.price.pull 2 0x20301)))
private theorem q101xRead26Ok : q101xRead26.Valid 5 Sample.U :=
  (((Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified14336.2.slice (i:=257) (m:=1) (by decide +kernel))).append ((Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified15872.2.pullFull 2 0x20301)))
private def q101xRead27 : Source := (((Grid.page14336.price.slice 256 1).append 1 (Grid.page13824.price.slice 384 1)).append 2 ((Grid.page14848.price.slice 128 1).append 1 (Grid.page15360.price.pull 2 0x30180)))
private theorem q101xRead27Ok : q101xRead27.Valid 5 Sample.U :=
  (((Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified13824.2.slice (i:=384) (m:=1) (by decide +kernel))).append ((Grid.verified14848.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified15360.2.pullFull 2 0x30180)))
private def q101xRead28 : Source := (((Grid.page14336.price.slice 257 1).append 1 (Grid.page13824.price.slice 385 1)).append 2 ((Grid.page14848.price.slice 129 1).append 1 (Grid.page15360.price.pull 2 0x30381)))
private theorem q101xRead28Ok : q101xRead28.Valid 5 Sample.U :=
  (((Grid.verified14336.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified13824.2.slice (i:=385) (m:=1) (by decide +kernel))).append ((Grid.verified14848.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified15360.2.pullFull 2 0x30381)))
private def q101xRead29 : Source := ((Grid.page512.discount.pull 3 0x7675903).append 3 (Grid.page1024.discount.pull 2 0x15602))
private theorem q101xRead29Ok : q101xRead29.Valid 5 Sample.v :=
  ((Grid.verified512.1.pullFull 3 0x7675903).append (Grid.verified1024.1.pullFull 2 0x15602))
private def q101xRead30 : Source := (Grid.page0.discount.pull 5 0x12b95ca64f26)
private theorem q101xRead30Ok : q101xRead30.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x12b95ca64f26)
private def q101xRead31 : Source := (((Grid.aux512.psi.slice 149 1).append 1 (Grid.aux768.psi.pull 3 0x3c1e0f0)).append 4 (Grid.aux1280.psi.slice 190 1))
private theorem q101xRead31Ok : q101xRead31.Valid 5 Sample.psi :=
  (((Grid.certified512.psi.slice (i:=149) (m:=1) (by decide +kernel)).append (Grid.certified768.psi.short 3 0x3c1e0f0 (by decide +kernel))).append (Grid.certified1280.psi.slice (i:=190) (m:=1) (by decide +kernel)))
private def q101xRead32 : Source := (((Grid.aux512.psi.slice 150 1).append 1 (Grid.aux768.psi.pull 3 0x3c5e2f1)).append 4 (Grid.aux1280.psi.slice 191 1))
private theorem q101xRead32Ok : q101xRead32.Valid 5 Sample.psi :=
  (((Grid.certified512.psi.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified768.psi.short 3 0x3c5e2f1 (by decide +kernel))).append (Grid.certified1280.psi.slice (i:=191) (m:=1) (by decide +kernel)))
private def q101xRead33 : Source := (((Grid.aux256.psi.slice 233 1).append 1 (Grid.aux512.psi.pull 3 0x2e170b8)).append 4 (Grid.aux1024.psi.slice 86 1))
private theorem q101xRead33Ok : q101xRead33.Valid 5 Sample.psi :=
  (((Grid.certified256.psi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.psi.short 3 0x2e170b8 (by decide +kernel))).append (Grid.certified1024.psi.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead34 : Source := (((Grid.aux768.psi.slice 91 1).append 1 (Grid.aux1280.psi.pull 3 0x164b259)).append 4 (Grid.aux1792.psi.slice 87 1))
private theorem q101xRead34Ok : q101xRead34.Valid 5 Sample.psi :=
  (((Grid.certified768.psi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified1280.psi.short 3 0x164b259 (by decide +kernel))).append (Grid.certified1792.psi.slice (i:=87) (m:=1) (by decide +kernel)))
private def q101xRead35 : Source := (((Grid.page0.discount.slice 489 1).append 1 (Grid.page512.discount.pull 3 0x2e170b8)).append 4 (Grid.page1024.discount.slice 86 1))
private theorem q101xRead35Ok : q101xRead35.Valid 5 Sample.v :=
  (((Grid.verified0.1.slice (i:=489) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 3 0x2e170b8)).append (Grid.verified1024.1.slice (i:=86) (m:=1) (by decide +kernel)))
private def q101xRead36 : Source := (((Grid.page512.discount.slice 346 1).append 1 (Grid.page1024.discount.pull 3 0x562b158)).append 4 (Grid.page1536.discount.slice 342 1))
private theorem q101xRead36Ok : q101xRead36.Valid 5 Sample.v :=
  (((Grid.verified512.1.slice (i:=346) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 3 0x562b158)).append (Grid.verified1536.1.slice (i:=342) (m:=1) (by decide +kernel)))
private def q101xRead37 : Source := ((Grid.page1024.discount.pull 4 0x94c45f033).append 4 (Grid.page1536.discount.slice 188 1))
private theorem q101xRead37Ok : q101xRead37.Valid 5 Sample.v :=
  ((Grid.verified1024.1.pullFull 4 0x94c45f033).append (Grid.verified1536.1.slice (i:=188) (m:=1) (by decide +kernel)))
private def q101xRead38 : Source := (((Grid.page1536.discount.slice 156 1).append 1 (Grid.page2048.discount.pull 3 0x662dd41)).append 4 (Grid.page3072.discount.slice 57 1))
private theorem q101xRead38Ok : q101xRead38.Valid 5 Sample.v :=
  (((Grid.verified1536.1.slice (i:=156) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.pullFull 3 0x662dd41)).append (Grid.verified3072.1.slice (i:=57) (m:=1) (by decide +kernel)))
def q101xInput : Cubes := ⟨⟨⟨packedWord(5,39,288234087003455488,0x6000000000c000000000c0000000000000000000000000000),true⟩,⟨packedWord(5,39,288234293161885696,0x6000000000c000000000c0000000000000000003000000000),true⟩⟩,⟨⟨packedWord(5,0,288230452018014060,0x0),true⟩,⟨packedWord(5,0,288230469610200105,0x0),true⟩⟩,⟨⟨packedWord(5,42,288232280902598656,0x232740000002edf0000000bb7c0000002edf00000000000000000),true⟩,⟨packedWord(5,42,288233086141857792,0x2edf00000005dbe000000176f80000005dbe00000000000000000),true⟩⟩,⟨⟨packedWord(5,0,288231475663339520,0x0),true⟩,⟨packedWord(5,0,288256764430778368,0x0),true⟩⟩⟩
def q101xLeaf : LeafData := ⟨⟨⟨q101xRead1,q101xRead2⟩,⟨⟨packedWord(5,30,288230414537981952,0x20000000800000010000000000000000000000),true⟩,⟨q101xRead3,q101xRead4⟩⟩,⟨⟨packedWord(5,32,288231723697700864,0xf0000000f0000000900000000000000000000000),true⟩,⟨q101xRead5,q101xRead6⟩⟩,⟨packedWord(5,0,288243311582626750,0x0),packedWord(5,0,288246311102839047,0x0)⟩,⟨q101xRead8,q101xRead10⟩,⟨⟨q101xRead11,⟨q101xRead12,q101xRead13⟩⟩,⟨q101xRead14,⟨q101xRead15,q101xRead16⟩⟩⟩,⟨q101xRead17,q101xRead18⟩,⟨q101xRead19,q101xRead20⟩,⟨⟨packedWord(5,30,288231476250937189,0x7d9c92500000000ff2a3999ca99154b0b6f72),packedWord(5,31,288231476850668394,0x1409a78b00000000810083da79d9dbf2e1bd502)⟩,⟨packedWord(5,37,288236655682054288,0xf40f8abdfacbf8f4b7aeff341a34000000000807acff79),packedWord(5,37,288238217781991737,0xec087809b9a7f0afde2a23950318000000000ce5989e63)⟩,⟨packedWord(5,38,288230579985228110,0x46c30f45e11b0c3d17846c30f45e386830c0d7),packedWord(5,39,288230655965295303,0x4d6ed9debe9addb3bd7d35bb677afd2a04435ac)⟩,⟨packedWord(5,30,288231437624905806,0x9a93c3d00000000f8c767e98c4fce963a96c6),true⟩,⟨packedWord(5,40,288231596014758258,0x871f8084ec4a611519054a611519054a611519050000000000),true⟩⟩⟩,⟨⟨q101xRead21,(some ⟨⟨q101xRead22,⟨q101xRead23,q101xRead24⟩⟩,⟨q101xRead12,q101xRead16⟩,⟨⟨q101xRead11,⟨q101xRead12,q101xRead13⟩⟩,⟨q101xRead14,⟨q101xRead15,q101xRead16⟩⟩⟩⟩)⟩,⟨⟨q101xRead25,q101xRead26⟩,⟨q101xRead27,q101xRead28⟩,q101xRead29,q101xRead30,⟨packedWord(5,34,288231497526670114,0x113390ab6988f18a4113390ab6),packedWord(5,34,288231502144144801,0x14f03591ab9e5f7aaae797deaa)⟩,⟨packedWord(5,38,288232614601341201,0x2bb1c0db20aec7036c81670b338770000000000000000000),packedWord(5,38,288232614602252638,0x2bb1c3491faec70d247d670b471a80000000000000000000)⟩,⟨packedWord(5,38,288232710981460221,0x292e9b5949a4ba6d65255410d9ede00000000015410d9ede),packedWord(5,38,288232710982451835,0x292e9dba63a4ba76e98d5410ed3ac00000000015410ed3ac)⟩⟩,⟨⟨packedWord(5,38,288230579985228110,0x46c30f45e11b0c3d17846c30f45e386830c0d7),packedWord(5,39,288230655965295303,0x4d6ed9debe9addb3bd7d35bb677afd2a04435ac),packedWord(5,39,288230612007097510,0x325139900664a273200cc944e6401c3133c5283),packedWord(5,39,288230612007097511,0x325139900664a273200cc944e6401c3133c5283)⟩,⟨packedWord(5,38,288231130014304116,0x4186805c95061a017254186805c9642299fd93),packedWord(5,37,288231241138181182,0x8b2a836ba459541b5d22caa0dae9b457d0470),packedWord(5,38,288231185235495584,0x44323b7b9910c8edee644323b7b9a0022e066d),packedWord(5,38,288231185235495585,0x44323b7b9910c8edee644323b7b9a0022e066d)⟩,⟨packedWord(5,36,288231288375783306,0xbf32f2485bf32f248565efac3da000000000000000000),packedWord(5,36,288231315739089089,0xa6ca5d9d2a6ca5d9d2594345d82000000000594345d82),packedWord(5,36,288231302496431270,0xb2c2fb4acb2c2fb4ac5f7e6072c00000000031552d96e),packedWord(5,36,288231302496431271,0xb2c2fb4acb2c2fb4ac5f7e6072c00000000031552d96e)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,36,288231345347106042,0x1859796228af7d49a44aad25fca000000000a6e2a0791),packedWord(5,36,288231397421845827,0x67aa910b8430e9a2f217ccdfb498320fa97e),packedWord(5,36,288231375867764074,0x6d52def053b541121600bb1518b8da0f7018),packedWord(5,36,288231375867764075,0x6d52def053b541121600bb1518b8da0f7018)⟩⟩,⟨packedWord(5,38,288232614601341201,0x2bb1c0db20aec7036c81670b338770000000000000000000),packedWord(5,38,288232710982451835,0x292e9dba63a4ba76e98d5410ed3ac00000000015410ed3ac),packedWord(5,38,288232663383624371,0x2a7924eb7aa9e493ade95de12ad8c0000000000b15148f4e),packedWord(5,38,288232663383624372,0x2a7924eb7aa9e493ade95de12ad8c0000000000b15148f4e)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨⟨packedWord(5,0,288243311582626750,0x0),packedWord(5,0,288246311102839047,0x0),packedWord(5,0,288244655523501169,0x0),packedWord(5,0,288244655523501170,0x0)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q101xRead31,q101xRead32⟩,⟨q101xRead12,q101xRead16⟩,⟨⟨q101xRead11,⟨q101xRead12,q101xRead13⟩⟩,⟨q101xRead14,⟨q101xRead15,q101xRead16⟩⟩⟩,⟨q101xRead33,q101xRead34⟩,⟨packedWord(5,37,288231242793079024,0x6ebd62cbc375eb165e1baf58b2f1c56bc64a6),packedWord(5,37,288231333334588725,0x5fe4f23ebaff2791f5d7f93c8faf2249d7f15)⟩⟩,⟨packedWord(5,38,288232515776818097,0x25ff82a209b7c8095b8577b2b2f0000000000005322bb64c),packedWord(5,38,288232686302077938,0x24b2cf70a5a7602be80d5915534400000000001ea18fa2f8),packedWord(5,38,288232597771995038,0x2571f4890db05dab79cd69fec0ca400000000010b1edbf97),packedWord(5,38,288232597771995039,0x2571f4890db05dab79cd69fec0ca400000000010b1edbf97)⟩⟩)⟩
theorem q101xLeafValid : q101xLeaf.Valid 5 := ⟨⟨⟨q101xRead1Ok,q101xRead2Ok⟩,⟨q101xRead3Ok,q101xRead4Ok⟩,⟨q101xRead5Ok,q101xRead6Ok⟩,⟨q101xRead8Ok,q101xRead10Ok⟩,⟨⟨q101xRead11Ok,⟨q101xRead12Ok,q101xRead13Ok⟩⟩,⟨q101xRead14Ok,⟨q101xRead15Ok,q101xRead16Ok⟩⟩⟩,⟨q101xRead17Ok,q101xRead18Ok⟩,⟨q101xRead19Ok,q101xRead20Ok⟩⟩,⟨⟨q101xRead21Ok,(by intro t ht; cases ht; exact ⟨⟨q101xRead22Ok,⟨q101xRead23Ok,q101xRead24Ok⟩⟩,⟨q101xRead12Ok,q101xRead16Ok⟩,⟨⟨q101xRead11Ok,⟨q101xRead12Ok,q101xRead13Ok⟩⟩,⟨q101xRead14Ok,⟨q101xRead15Ok,q101xRead16Ok⟩⟩⟩⟩)⟩,⟨⟨q101xRead25Ok,q101xRead26Ok⟩,⟨q101xRead27Ok,q101xRead28Ok⟩,q101xRead29Ok,q101xRead30Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q101xRead31Ok,q101xRead32Ok⟩,⟨q101xRead12Ok,q101xRead16Ok⟩,⟨⟨q101xRead11Ok,⟨q101xRead12Ok,q101xRead13Ok⟩⟩,⟨q101xRead14Ok,⟨q101xRead15Ok,q101xRead16Ok⟩⟩⟩,⟨q101xRead33Ok,q101xRead34Ok⟩⟩)⟩
def q101xPay : BasicRead := ⟨⟨q101xRead35,q101xRead36⟩,⟨q101xRead37,q101xRead38⟩,(.right ⟨packedWord(5,42,288237140875562699,0x2759a2c69b09d668b1a6c144d1e23230102e8ecdf980000000000),packedWord(5,42,288239235379521708,0x2bd92b06dfdaf64ac1b7f5432409a48e00000000001a9641dbade)⟩ ⟨⟨packedWord(5,38,288232614601341201,0x2bb1c0db20aec7036c81670b338770000000000000000000),packedWord(5,38,288232710982451835,0x292e9dba63a4ba76e98d5410ed3ac00000000015410ed3ac)⟩,⟨packedWord(5,36,288230434973799792,0x4bccdcc18556c58c8c614e71e469f54da987),packedWord(5,38,288230499603870200,0x38dc457740fd5edeee0472350631ebfd0bba99)⟩⟩),⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩⟩
theorem q101xPayValid : q101xPay.Valid 5 := ⟨⟨q101xRead35Ok,q101xRead36Ok⟩,⟨q101xRead37Ok,q101xRead38Ok⟩⟩
theorem q101xCheck : Mixed.ExactPayment.basic q101xLeaf 5 pMidSeven .post q101xInput q101xPay = true := by decide +kernel
theorem q101xDone  : Solved pMidSeven .post 1 5 q101xInput := Mixed.ExactPayment.basic_sound q101xLeafValid q101xPayValid q101xCheck
end FreeOrder.FullInfo.Packed.GenSevenPost
