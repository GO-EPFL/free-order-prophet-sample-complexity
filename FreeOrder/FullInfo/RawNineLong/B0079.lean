import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenRawNineLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q79xRead1 : Source := (((Grid.page15360.discount.slice 0 1).append 1 (Grid.page4608.discount.slice 0 1)).append 2 ((Grid.page6656.discount.slice 256 1).append 1 (Grid.page6144.discount.slice 384 1)))
private theorem q79xRead1Ok : q79xRead1.Valid 4 Sample.v :=
  (((Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=384) (m:=1) (by decide +kernel))))
private def q79xRead2 : Source := (((Grid.page15360.discount.slice 384 1).append 1 (Grid.page4608.discount.slice 384 1)).append 2 ((Grid.page7168.discount.slice 128 1).append 1 (Grid.page6656.discount.slice 256 1)))
private theorem q79xRead2Ok : q79xRead2.Valid 4 Sample.v :=
  (((Grid.verified15360.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=384) (m:=1) (by decide +kernel))).append ((Grid.verified7168.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel))))
private def q79xRead3 : Source := (Grid.page0.discount.pull 4 0x44af802e4)
private theorem q79xRead3Ok : q79xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x44af802e4)
private def q79xRead4 : Source := (Grid.page0.discount.pull 4 0x452fc04e5)
private theorem q79xRead4Ok : q79xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x452fc04e5)
private def q79xRead5 : Source := (((Grid.page4096.discount.slice 332 1).append 1 (Grid.page2560.discount.slice 464 1)).append 2 ((Grid.page3072.discount.slice 506 1).append 1 (Grid.page3584.discount.slice 115 1)))
private theorem q79xRead5Ok : q79xRead5.Valid 4 Sample.v :=
  (((Grid.verified4096.1.slice (i:=332) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=464) (m:=1) (by decide +kernel))).append ((Grid.verified3072.1.slice (i:=506) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=115) (m:=1) (by decide +kernel))))
private def q79xRead6 : Source := (((Grid.page4096.discount.slice 333 1).append 1 (Grid.page2560.discount.slice 465 1)).append 2 ((Grid.page3072.discount.slice 507 1).append 1 (Grid.page3584.discount.slice 116 1)))
private theorem q79xRead6Ok : q79xRead6.Valid 4 Sample.v :=
  (((Grid.verified4096.1.slice (i:=333) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=465) (m:=1) (by decide +kernel))).append ((Grid.verified3072.1.slice (i:=507) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=116) (m:=1) (by decide +kernel))))
private def q79xRead7 : Source := (((Grid.page7168.discount.slice 166 1).append 1 (Grid.page2560.discount.slice 80 1)).append 2 (Grid.page3072.discount.pull 2 0x1e67a))
private theorem q79xRead7Ok : q79xRead7.Valid 4 Sample.v :=
  (((Grid.verified7168.1.slice (i:=166) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=80) (m:=1) (by decide +kernel))).append (Grid.verified3072.1.pullFull 2 0x1e67a))
private def q79xRead8 : Source := (((Grid.page8704.discount.slice 246 1).append 1 (Grid.page3072.discount.slice 213 1)).append 2 (Grid.page3584.discount.pull 2 0x2bd00))
private theorem q79xRead8Ok : q79xRead8.Valid 4 Sample.v :=
  (((Grid.verified8704.1.slice (i:=246) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=213) (m:=1) (by decide +kernel))).append (Grid.verified3584.1.pullFull 2 0x2bd00))
private def q79xRead9 : Source := (((Grid.aux6656.phi.slice 137 1).append 1 (Grid.aux1536.phi.slice 170 1)).append 2 ((Grid.aux3328.phi.slice 127 1).append 1 (Grid.aux2816.phi.slice 161 1)))
private theorem q79xRead9Ok : q79xRead9.Valid 4 Sample.phi :=
  (((Grid.certified6656.phi.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.slice (i:=170) (m:=1) (by decide +kernel))).append ((Grid.certified3328.phi.slice (i:=127) (m:=1) (by decide +kernel)).append (Grid.certified2816.phi.slice (i:=161) (m:=1) (by decide +kernel))))
private def q79xRead10 : Source := (((Grid.aux6656.dphi.slice 137 1).append 1 (Grid.aux1536.dphi.slice 170 1)).append 2 ((Grid.aux3328.dphi.slice 127 1).append 1 (Grid.aux2816.dphi.slice 161 1)))
private theorem q79xRead10Ok : q79xRead10.Valid 4 Sample.dphi :=
  (((Grid.certified6656.dphi.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=170) (m:=1) (by decide +kernel))).append ((Grid.certified3328.dphi.slice (i:=127) (m:=1) (by decide +kernel)).append (Grid.certified2816.dphi.slice (i:=161) (m:=1) (by decide +kernel))))
private def q79xRead11 : Source := (((Grid.aux6656.dphi.slice 138 1).append 1 (Grid.aux1536.dphi.slice 171 1)).append 2 ((Grid.aux3328.dphi.slice 128 1).append 1 (Grid.aux2816.dphi.slice 162 1)))
private theorem q79xRead11Ok : q79xRead11.Valid 4 Sample.dphi :=
  (((Grid.certified6656.dphi.slice (i:=138) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=171) (m:=1) (by decide +kernel))).append ((Grid.certified3328.dphi.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified2816.dphi.slice (i:=162) (m:=1) (by decide +kernel))))
private def q79xRead12 : Source := (((Grid.aux7936.phi.slice 89 1).append 1 (Grid.aux1792.phi.slice 176 1)).append 2 ((Grid.aux3584.phi.slice 134 1).append 1 (Grid.aux3072.phi.slice 141 1)))
private theorem q79xRead12Ok : q79xRead12.Valid 4 Sample.phi :=
  (((Grid.certified7936.phi.slice (i:=89) (m:=1) (by decide +kernel)).append (Grid.certified1792.phi.slice (i:=176) (m:=1) (by decide +kernel))).append ((Grid.certified3584.phi.slice (i:=134) (m:=1) (by decide +kernel)).append (Grid.certified3072.phi.slice (i:=141) (m:=1) (by decide +kernel))))
private def q79xRead13 : Source := (((Grid.aux7936.dphi.slice 89 1).append 1 (Grid.aux1792.dphi.slice 176 1)).append 2 ((Grid.aux3584.dphi.slice 134 1).append 1 (Grid.aux3072.dphi.slice 141 1)))
private theorem q79xRead13Ok : q79xRead13.Valid 4 Sample.dphi :=
  (((Grid.certified7936.dphi.slice (i:=89) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=176) (m:=1) (by decide +kernel))).append ((Grid.certified3584.dphi.slice (i:=134) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=141) (m:=1) (by decide +kernel))))
private def q79xRead14 : Source := (((Grid.aux7936.dphi.slice 90 1).append 1 (Grid.aux1792.dphi.slice 177 1)).append 2 ((Grid.aux3584.dphi.slice 135 1).append 1 (Grid.aux3072.dphi.slice 142 1)))
private theorem q79xRead14Ok : q79xRead14.Valid 4 Sample.dphi :=
  (((Grid.certified7936.dphi.slice (i:=90) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=177) (m:=1) (by decide +kernel))).append ((Grid.certified3584.dphi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=142) (m:=1) (by decide +kernel))))
private def q79xRead15 : Source := (((Grid.aux6656.sinc.slice 137 1).append 1 (Grid.aux1536.sinc.slice 170 1)).append 2 ((Grid.aux3328.sinc.slice 127 1).append 1 (Grid.aux2816.sinc.slice 161 1)))
private theorem q79xRead15Ok : q79xRead15.Valid 4 Sample.sinc :=
  (((Grid.certified6656.sinc.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=170) (m:=1) (by decide +kernel))).append ((Grid.certified3328.sinc.slice (i:=127) (m:=1) (by decide +kernel)).append (Grid.certified2816.sinc.slice (i:=161) (m:=1) (by decide +kernel))))
private def q79xRead16 : Source := (((Grid.aux7936.sinc.slice 90 1).append 1 (Grid.aux1792.sinc.slice 177 1)).append 2 ((Grid.aux3584.sinc.slice 135 1).append 1 (Grid.aux3072.sinc.slice 142 1)))
private theorem q79xRead16Ok : q79xRead16.Valid 4 Sample.sinc :=
  (((Grid.certified7936.sinc.slice (i:=90) (m:=1) (by decide +kernel)).append (Grid.certified1792.sinc.slice (i:=177) (m:=1) (by decide +kernel))).append ((Grid.certified3584.sinc.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified3072.sinc.slice (i:=142) (m:=1) (by decide +kernel))))
private def q79xRead17 : Source := (((Grid.aux6656.th.slice 137 1).append 1 (Grid.aux1536.th.slice 170 1)).append 2 ((Grid.aux3328.th.slice 127 1).append 1 (Grid.aux2816.th.slice 161 1)))
private theorem q79xRead17Ok : q79xRead17.Valid 4 Sample.th :=
  (((Grid.certified6656.th.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.slice (i:=170) (m:=1) (by decide +kernel))).append ((Grid.certified3328.th.slice (i:=127) (m:=1) (by decide +kernel)).append (Grid.certified2816.th.slice (i:=161) (m:=1) (by decide +kernel))))
private def q79xRead18 : Source := (((Grid.aux7936.th.slice 90 1).append 1 (Grid.aux1792.th.slice 177 1)).append 2 ((Grid.aux3584.th.slice 135 1).append 1 (Grid.aux3072.th.slice 142 1)))
private theorem q79xRead18Ok : q79xRead18.Valid 4 Sample.th :=
  (((Grid.certified7936.th.slice (i:=90) (m:=1) (by decide +kernel)).append (Grid.certified1792.th.slice (i:=177) (m:=1) (by decide +kernel))).append ((Grid.certified3584.th.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified3072.th.slice (i:=142) (m:=1) (by decide +kernel))))
private def q79xRead19 : Source := (((Grid.page15360.discount.slice 192 1).append 1 (Grid.page4608.discount.slice 192 1)).append 2 (Grid.page6656.discount.pull 2 0x81c0))
private theorem q79xRead19Ok : q79xRead19.Valid 4 Sample.v :=
  (((Grid.verified15360.1.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=192) (m:=1) (by decide +kernel))).append (Grid.verified6656.1.pullFull 2 0x81c0))
private def q79xRead20 : Source := (((Grid.aux7168.phi.slice 228 1).append 1 (Grid.aux1792.phi.slice 45 1)).append 2 ((Grid.aux3584.phi.slice 2 1).append 1 (Grid.aux3072.phi.slice 23 1)))
private theorem q79xRead20Ok : q79xRead20.Valid 4 Sample.phi :=
  (((Grid.certified7168.phi.slice (i:=228) (m:=1) (by decide +kernel)).append (Grid.certified1792.phi.slice (i:=45) (m:=1) (by decide +kernel))).append ((Grid.certified3584.phi.slice (i:=2) (m:=1) (by decide +kernel)).append (Grid.certified3072.phi.slice (i:=23) (m:=1) (by decide +kernel))))
private def q79xRead21 : Source := (((Grid.aux7168.dphi.slice 228 1).append 1 (Grid.aux1792.dphi.slice 45 1)).append 2 ((Grid.aux3584.dphi.slice 2 1).append 1 (Grid.aux3072.dphi.slice 23 1)))
private theorem q79xRead21Ok : q79xRead21.Valid 4 Sample.dphi :=
  (((Grid.certified7168.dphi.slice (i:=228) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=45) (m:=1) (by decide +kernel))).append ((Grid.certified3584.dphi.slice (i:=2) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=23) (m:=1) (by decide +kernel))))
private def q79xRead22 : Source := (((Grid.aux7168.dphi.slice 229 1).append 1 (Grid.aux1792.dphi.slice 46 1)).append 2 ((Grid.aux3584.dphi.slice 3 1).append 1 (Grid.aux3072.dphi.slice 24 1)))
private theorem q79xRead22Ok : q79xRead22.Valid 4 Sample.dphi :=
  (((Grid.certified7168.dphi.slice (i:=229) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=46) (m:=1) (by decide +kernel))).append ((Grid.certified3584.dphi.slice (i:=3) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=24) (m:=1) (by decide +kernel))))
private def q79xRead23 : Source := (((Grid.page15360.price.slice 0 1).append 1 (Grid.page4608.price.slice 0 1)).append 2 ((Grid.page6656.price.slice 256 1).append 1 (Grid.page6144.price.slice 384 1)))
private theorem q79xRead23Ok : q79xRead23.Valid 4 Sample.U :=
  (((Grid.verified15360.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified4608.2.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified6656.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified6144.2.slice (i:=384) (m:=1) (by decide +kernel))))
private def q79xRead24 : Source := (((Grid.page15360.price.slice 385 1).append 1 (Grid.page4608.price.slice 385 1)).append 2 ((Grid.page7168.price.slice 129 1).append 1 (Grid.page6656.price.slice 257 1)))
private theorem q79xRead24Ok : q79xRead24.Valid 4 Sample.U :=
  (((Grid.verified15360.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified4608.2.slice (i:=385) (m:=1) (by decide +kernel))).append ((Grid.verified7168.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified6656.2.slice (i:=257) (m:=1) (by decide +kernel))))
private def q79xRead25 : Source := (((Grid.page15360.price.slice 192 1).append 1 (Grid.page4608.price.slice 192 1)).append 2 (Grid.page6656.price.pull 2 0x81c0))
private theorem q79xRead25Ok : q79xRead25.Valid 4 Sample.U :=
  (((Grid.verified15360.2.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified4608.2.slice (i:=192) (m:=1) (by decide +kernel))).append (Grid.verified6656.2.pullFull 2 0x81c0))
private def q79xRead26 : Source := (((Grid.page15360.price.slice 193 1).append 1 (Grid.page4608.price.slice 193 1)).append 2 (Grid.page6656.price.pull 2 0x83c1))
private theorem q79xRead26Ok : q79xRead26.Valid 4 Sample.U :=
  (((Grid.verified15360.2.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.verified4608.2.slice (i:=193) (m:=1) (by decide +kernel))).append (Grid.verified6656.2.pullFull 2 0x83c1))
private def q79xRead27 : Source := ((Grid.page512.discount.slice 471 1).append 1 (Grid.page0.discount.pull 3 0x56bba9d))
private theorem q79xRead27Ok : q79xRead27.Valid 4 Sample.v :=
  ((Grid.verified512.1.slice (i:=471) (m:=1) (by decide +kernel)).append (Grid.verified0.1.pullFull 3 0x56bba9d))
private def q79xRead28 : Source := (Grid.page0.discount.pull 4 0x71ca4c16f)
private theorem q79xRead28Ok : q79xRead28.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x71ca4c16f)
private def q79xRead29 : Source := (((Grid.aux7168.psi.slice 228 1).append 1 (Grid.aux1792.psi.slice 45 1)).append 2 ((Grid.aux3584.psi.slice 2 1).append 1 (Grid.aux3072.psi.slice 23 1)))
private theorem q79xRead29Ok : q79xRead29.Valid 4 Sample.psi :=
  (((Grid.certified7168.psi.slice (i:=228) (m:=1) (by decide +kernel)).append (Grid.certified1792.psi.slice (i:=45) (m:=1) (by decide +kernel))).append ((Grid.certified3584.psi.slice (i:=2) (m:=1) (by decide +kernel)).append (Grid.certified3072.psi.slice (i:=23) (m:=1) (by decide +kernel))))
private def q79xRead30 : Source := (((Grid.aux7168.psi.slice 229 1).append 1 (Grid.aux1792.psi.slice 46 1)).append 2 ((Grid.aux3584.psi.slice 3 1).append 1 (Grid.aux3072.psi.slice 24 1)))
private theorem q79xRead30Ok : q79xRead30.Valid 4 Sample.psi :=
  (((Grid.certified7168.psi.slice (i:=229) (m:=1) (by decide +kernel)).append (Grid.certified1792.psi.slice (i:=46) (m:=1) (by decide +kernel))).append ((Grid.certified3584.psi.slice (i:=3) (m:=1) (by decide +kernel)).append (Grid.certified3072.psi.slice (i:=24) (m:=1) (by decide +kernel))))
private def q79xRead31 : Source := (((Grid.aux6656.psi.slice 137 1).append 1 (Grid.aux1536.psi.slice 170 1)).append 2 ((Grid.aux3328.psi.slice 127 1).append 1 (Grid.aux2816.psi.slice 161 1)))
private theorem q79xRead31Ok : q79xRead31.Valid 4 Sample.psi :=
  (((Grid.certified6656.psi.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified1536.psi.slice (i:=170) (m:=1) (by decide +kernel))).append ((Grid.certified3328.psi.slice (i:=127) (m:=1) (by decide +kernel)).append (Grid.certified2816.psi.slice (i:=161) (m:=1) (by decide +kernel))))
private def q79xRead32 : Source := (((Grid.aux7936.psi.slice 90 1).append 1 (Grid.aux1792.psi.slice 177 1)).append 2 ((Grid.aux3584.psi.slice 135 1).append 1 (Grid.aux3072.psi.slice 142 1)))
private theorem q79xRead32Ok : q79xRead32.Valid 4 Sample.psi :=
  (((Grid.certified7936.psi.slice (i:=90) (m:=1) (by decide +kernel)).append (Grid.certified1792.psi.slice (i:=177) (m:=1) (by decide +kernel))).append ((Grid.certified3584.psi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified3072.psi.slice (i:=142) (m:=1) (by decide +kernel))))
def q79xInput : Cubes := ⟨⟨⟨packedWord(4,42,288231613102292992,0x1e000000000900000000000000000002a000000000),true⟩,⟨packedWord(4,42,288231716181508096,0x1e000000000900000000000000000002a000000000),true⟩⟩,⟨⟨packedWord(4,35,288230492699944288,0x116872b02000000000000000000),true⟩,⟨packedWord(4,35,288230502045793124,0x45a1cac09a1cac083516872b02000000000),true⟩⟩,⟨⟨packedWord(4,44,288234696620376064,0x2edf00000002edf000000000000000000bb7c0000000),true⟩,⟨packedWord(4,44,288237917577412608,0x5dbe00000002edf000000000000000000a40c8000000),true⟩⟩,⟨⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨packedWord(4,0,288231475663339520,0x0),true⟩⟩⟩
def q79xLeaf : LeafData := ⟨⟨⟨q79xRead1,q79xRead2⟩,⟨⟨packedWord(4,36,288230376420147200,0x880000000bd0000000000000000e30000000),true⟩,⟨q79xRead3,q79xRead4⟩⟩,⟨⟨packedWord(4,39,288231187900530688,0x54600000008a8000000000000000057c0000000),true⟩,⟨q79xRead5,q79xRead6⟩⟩,⟨packedWord(4,41,288238229806195839,0x7e5d5c783700000000001f97571e0dd973c86c9b8),packedWord(4,41,288239315270636782,0xa6e59247b1800000000029b96491ec74dcb248f63)⟩,⟨q79xRead7,q79xRead8⟩,⟨⟨q79xRead9,⟨q79xRead10,q79xRead11⟩⟩,⟨q79xRead12,⟨q79xRead13,q79xRead14⟩⟩⟩,⟨q79xRead15,q79xRead16⟩,⟨q79xRead17,q79xRead18⟩,⟨⟨packedWord(4,38,288231489747623249,0xa29c3e2deab14370cd2f47b85b778000000000),packedWord(4,39,288231507147601623,0x6fdff452c4f340888d6ed03f02f270000000000)⟩,⟨packedWord(4,41,288234577181108580,0xe707c84d3c44e68752213057b56b4960000000000),packedWord(4,42,288235135900022319,0x9f9a77cc9358370dae3e28bd2833a2100000000000)⟩,⟨packedWord(4,38,288230440405777949,0x4e886cf4e53ba9f42f4a6124abfbc000000000),packedWord(4,38,288230446420542429,0x53da3804554f68e0115c3275cbba8000000000)⟩,⟨packedWord(4,40,288230376151711744,0xf57e3d1677),true⟩,⟨packedWord(4,41,288232019602524811,0x31b0f7759597d360c6c840000000001277b990f4b),true⟩⟩⟩,⟨⟨q79xRead19,(some ⟨⟨q79xRead20,⟨q79xRead21,q79xRead22⟩⟩,⟨q79xRead10,q79xRead14⟩,⟨⟨q79xRead9,⟨q79xRead10,q79xRead11⟩⟩,⟨q79xRead12,⟨q79xRead13,q79xRead14⟩⟩⟩⟩)⟩,⟨⟨q79xRead23,q79xRead24⟩,⟨q79xRead25,q79xRead26⟩,q79xRead27,q79xRead28,⟨packedWord(4,39,288231499722530939,0x6900ca44e4b8febbda6f2e9f750748000000000),packedWord(4,39,288231502144144801,0x763574f8e4cfc0399a0ba7303ca9b8000000000)⟩,⟨packedWord(4,41,288231442214960554,0x1748cdea520e431f9fe2000000000013ca96d5687),packedWord(4,41,288231442215167282,0x1748ce900a0e43200759400000000013ca97a854b)⟩,⟨packedWord(4,41,288231478584408679,0x184a5a95b20ed96e3cd7800000000013e54a6197a),packedWord(4,41,288231478584629753,0x184a5b489b0ed96eac51c00000000013e54b3a7a8)⟩⟩,⟨⟨packedWord(4,38,288230440405777949,0x4e886cf4e53ba9f42f4a6124abfbc000000000),packedWord(4,38,288230446420542429,0x53da3804554f68e0115c3275cbba8000000000),packedWord(4,38,288230443278694634,0x511c4f797d454442c05b3806247d0000000000),packedWord(4,38,288230443278694635,0x511c4f797d454442c05b3806247d0000000000)⟩,⟨packedWord(4,39,288230747694079218,0x71ea1992babebdf788aeb34b476160000000000),packedWord(4,39,288230789718840316,0x67e0e25260aa41f4c042a37787fc28000000000),packedWord(4,39,288230768015938720,0x6d23de2b5cb4fbd01a66abfa38a418000000000),packedWord(4,39,288230768015938721,0x6d23de2b5cb4fbd01a66abfa38a418000000000)⟩,⟨packedWord(4,40,288230749131152725,0x1c8710532b227e0d0ff600000000008980ab36ba),packedWord(4,40,288230772572600093,0x1d08d51b13230749d3410000000000868e1bba85),packedWord(4,40,288230760769374402,0x1ccb8424da22c7124d4f000000000088120c7c3f),packedWord(4,40,288230760769374403,0x1ccb8424da22c7124d4f000000000088120c7c3f)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,39,288230815350813948,0x17ec0c4d3c0a8dea0f3d047decb19),packedWord(4,39,288230860781421252,0x17c71f0e942cc767357ceea6355fa),packedWord(4,39,288230837718801128,0x17e78aa9bc1a909955ccfb9ee1827),packedWord(4,39,288230837718801129,0x17e78aa9bc1a909955ccfb9ee1827)⟩⟩,⟨packedWord(4,41,288231442214960554,0x1748cdea520e431f9fe2000000000013ca96d5687),packedWord(4,41,288231478584629753,0x184a5b489b0ed96eac51c00000000013e54b3a7a8),packedWord(4,41,288231460157192317,0x17cb3b414c0e8f4d1019c00000000013d9862b85d),packedWord(4,41,288231460157192318,0x17cb3b414c0e8f4d1019c00000000013d9862b85d)⟩,⟨packedWord(4,41,288231107478925874,0x450350cf0c076119b4dbd1da77867b),packedWord(4,42,288231242750622753,0x13d4c0fcc004a81118afe3247b58859),packedWord(4,41,288231171672875788,0x49fc537a58142dd4e135ff3e361858),packedWord(4,41,288231171672875789,0x49fc537a58142dd4e135ff3e361858)⟩,⟨⟨packedWord(4,41,288238229806195839,0x7e5d5c783700000000001f97571e0dd973c86c9b8),packedWord(4,41,288239315270636782,0xa6e59247b1800000000029b96491ec74dcb248f63),packedWord(4,41,288238737456865965,0x90851825c5000000000024214609715773a372646),packedWord(4,41,288238737456865966,0x90851825c5000000000024214609715773a372646)⟩,⟨packedWord(4,41,288231107478925874,0x450350cf0c076119b4dbd1da77867b),packedWord(4,42,288231242750622753,0x13d4c0fcc004a81118afe3247b58859),packedWord(4,41,288231171672875788,0x49fc537a58142dd4e135ff3e361858),packedWord(4,41,288231171672875789,0x49fc537a58142dd4e135ff3e361858)⟩,packedWord(4,41,288231107478925874,0x450350cf0c076119b4dbd1da77867b),packedWord(4,42,288231242750622753,0x13d4c0fcc004a81118afe3247b58859)⟩⟩,(some ⟨⟨⟨q79xRead29,q79xRead30⟩,⟨q79xRead10,q79xRead14⟩,⟨⟨q79xRead9,⟨q79xRead10,q79xRead11⟩⟩,⟨q79xRead12,⟨q79xRead13,q79xRead14⟩⟩⟩,⟨q79xRead31,q79xRead32⟩,⟨packedWord(4,39,288230729634189907,0xac929dcbcf2b682a11cfa8d5d28e40000000000),packedWord(4,39,288230805047402217,0x94839b940afca4035e0b54202e53c0000000000)⟩⟩,⟨packedWord(4,40,288231351283288392,0x18a3805e971a91810bbd0000000000bdde3be399),packedWord(4,40,288231402198622316,0x1af6c53e431df10aa5480000000000e795a04fe0),packedWord(4,40,288231376093244206,0x19c20350ab1c2f1112f20000000000d14294277d),packedWord(4,40,288231376093244207,0x19c20350ab1c2f1112f20000000000d14294277d)⟩⟩)⟩
theorem q79xLeafValid : q79xLeaf.Valid 4 := ⟨⟨⟨q79xRead1Ok,q79xRead2Ok⟩,⟨q79xRead3Ok,q79xRead4Ok⟩,⟨q79xRead5Ok,q79xRead6Ok⟩,⟨q79xRead7Ok,q79xRead8Ok⟩,⟨⟨q79xRead9Ok,⟨q79xRead10Ok,q79xRead11Ok⟩⟩,⟨q79xRead12Ok,⟨q79xRead13Ok,q79xRead14Ok⟩⟩⟩,⟨q79xRead15Ok,q79xRead16Ok⟩,⟨q79xRead17Ok,q79xRead18Ok⟩⟩,⟨⟨q79xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q79xRead20Ok,⟨q79xRead21Ok,q79xRead22Ok⟩⟩,⟨q79xRead10Ok,q79xRead14Ok⟩,⟨⟨q79xRead9Ok,⟨q79xRead10Ok,q79xRead11Ok⟩⟩,⟨q79xRead12Ok,⟨q79xRead13Ok,q79xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q79xRead23Ok,q79xRead24Ok⟩,⟨q79xRead25Ok,q79xRead26Ok⟩,q79xRead27Ok,q79xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q79xRead29Ok,q79xRead30Ok⟩,⟨q79xRead10Ok,q79xRead14Ok⟩,⟨⟨q79xRead9Ok,⟨q79xRead10Ok,q79xRead11Ok⟩⟩,⟨q79xRead12Ok,⟨q79xRead13Ok,q79xRead14Ok⟩⟩⟩,⟨q79xRead31Ok,q79xRead32Ok⟩⟩)⟩
theorem q79xCheck : Mixed.LeafData.direct q79xLeaf 4 pMidNine .long q79xInput = true := by decide +kernel
theorem q79xDone  : Solved pMidNine .long 1 4 q79xInput := Mixed.direct q79xLeafValid q79xCheck
end FreeOrder.FullInfo.Packed.GenRawNineLong
