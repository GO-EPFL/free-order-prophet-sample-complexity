import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q667xRead1 : Source := (((Grid.page11264.discount.slice 256 1).append 1 (Grid.page11776.discount.slice 128 1)).append 2 (Grid.page12288.discount.pull 2 0x30000))
private theorem q667xRead1Ok : q667xRead1.Valid 4 Sample.v :=
  (((Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified12288.1.pullFull 2 0x30000))
private def q667xRead2 : Source := (((Grid.page11776.discount.slice 128 1).append 1 (Grid.page12288.discount.pull 2 0x30000)).append 3 (Grid.page12800.discount.slice 256 1))
private theorem q667xRead2Ok : q667xRead2.Valid 4 Sample.v :=
  (((Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 2 0x30000)).append (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q667xRead3 : Source := (Grid.page0.discount.slice 80 4)
private theorem q667xRead3Ok : q667xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.slice (i:=80) (m:=4) (by decide +kernel))
private def q667xRead4 : Source := (Grid.page0.discount.slice 81 4)
private theorem q667xRead4Ok : q667xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.slice (i:=81) (m:=4) (by decide +kernel))
private def q667xRead5 : Source := (Grid.page5632.discount.pull 4 0x743658eb1)
private theorem q667xRead5Ok : q667xRead5.Valid 4 Sample.v :=
  (Grid.verified5632.1.pullFull 4 0x743658eb1)
private def q667xRead6 : Source := (Grid.page5632.discount.pull 4 0x74b6990b2)
private theorem q667xRead6Ok : q667xRead6.Valid 4 Sample.v :=
  (Grid.verified5632.1.pullFull 4 0x74b6990b2)
private def q667xRead7 : Source := (((Grid.page10752.discount.slice 212 1).append 1 (Grid.page11264.discount.pull 2 0x3a854)).append 3 (Grid.page11776.discount.slice 340 1))
private theorem q667xRead7Ok : q667xRead7.Valid 4 Sample.v :=
  (((Grid.verified10752.1.slice (i:=212) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.pullFull 2 0x3a854)).append (Grid.verified11776.1.slice (i:=340) (m:=1) (by decide +kernel)))
private def q667xRead8 : Source := (((Grid.page11264.discount.slice 278 1).append 1 (Grid.page11776.discount.slice 150 1)).append 2 (Grid.page12288.discount.pull 2 0x32c16))
private theorem q667xRead8Ok : q667xRead8.Valid 4 Sample.v :=
  (((Grid.verified11264.1.slice (i:=278) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=150) (m:=1) (by decide +kernel))).append (Grid.verified12288.1.pullFull 2 0x32c16))
private def q667xRead9 : Source := (Grid.aux256.phi.pull 4 0x349a4d269)
private theorem q667xRead9Ok : q667xRead9.Valid 4 Sample.phi :=
  (Grid.certified256.phi.short 4 0x349a4d269 (by decide +kernel))
private def q667xRead10 : Source := (Grid.aux256.dphi.pull 4 0x349a4d269)
private theorem q667xRead10Ok : q667xRead10.Valid 4 Sample.dphi :=
  (Grid.certified256.dphi.short 4 0x349a4d269 (by decide +kernel))
private def q667xRead11 : Source := (Grid.aux256.dphi.pull 4 0x351a8d46a)
private theorem q667xRead11Ok : q667xRead11.Valid 4 Sample.dphi :=
  (Grid.certified256.dphi.short 4 0x351a8d46a (by decide +kernel))
private def q667xRead12 : Source := (Grid.aux512.phi.pull 4 0x158ac562b)
private theorem q667xRead12Ok : q667xRead12.Valid 4 Sample.phi :=
  (Grid.certified512.phi.short 4 0x158ac562b (by decide +kernel))
private def q667xRead13 : Source := (Grid.aux512.dphi.pull 4 0x158ac562b)
private theorem q667xRead13Ok : q667xRead13.Valid 4 Sample.dphi :=
  (Grid.certified512.dphi.short 4 0x158ac562b (by decide +kernel))
private def q667xRead14 : Source := (Grid.aux512.dphi.pull 4 0x160b0582c)
private theorem q667xRead14Ok : q667xRead14.Valid 4 Sample.dphi :=
  (Grid.certified512.dphi.short 4 0x160b0582c (by decide +kernel))
private def q667xRead15 : Source := (Grid.aux256.sinc.pull 4 0x349a4d269)
private theorem q667xRead15Ok : q667xRead15.Valid 4 Sample.sinc :=
  (Grid.certified256.sinc.short 4 0x349a4d269 (by decide +kernel))
private def q667xRead16 : Source := (Grid.aux512.sinc.pull 4 0x160b0582c)
private theorem q667xRead16Ok : q667xRead16.Valid 4 Sample.sinc :=
  (Grid.certified512.sinc.short 4 0x160b0582c (by decide +kernel))
private def q667xRead17 : Source := (Grid.aux256.th.pull 4 0x349a4d269)
private theorem q667xRead17Ok : q667xRead17.Valid 4 Sample.th :=
  (Grid.certified256.th.short 4 0x349a4d269 (by decide +kernel))
private def q667xRead18 : Source := (Grid.aux512.th.pull 4 0x160b0582c)
private theorem q667xRead18Ok : q667xRead18.Valid 4 Sample.th :=
  (Grid.certified512.th.short 4 0x160b0582c (by decide +kernel))
private def q667xRead19 : Source := (((Grid.page11264.discount.slice 448 1).append 1 (Grid.page11776.discount.slice 320 1)).append 2 ((Grid.page12288.discount.slice 192 1).append 1 (Grid.page12800.discount.slice 64 1)))
private theorem q667xRead19Ok : q667xRead19.Valid 4 Sample.v :=
  (((Grid.verified11264.1.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=320) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.slice (i:=64) (m:=1) (by decide +kernel))))
private def q667xRead20 : Source := (Grid.aux256.phi.pull 4 0x62b158ac5)
private theorem q667xRead20Ok : q667xRead20.Valid 4 Sample.phi :=
  (Grid.certified256.phi.short 4 0x62b158ac5 (by decide +kernel))
private def q667xRead21 : Source := (Grid.aux256.dphi.pull 4 0x62b158ac5)
private theorem q667xRead21Ok : q667xRead21.Valid 4 Sample.dphi :=
  (Grid.certified256.dphi.short 4 0x62b158ac5 (by decide +kernel))
private def q667xRead22 : Source := (Grid.aux256.dphi.pull 4 0x633198cc6)
private theorem q667xRead22Ok : q667xRead22.Valid 4 Sample.dphi :=
  (Grid.certified256.dphi.short 4 0x633198cc6 (by decide +kernel))
private def q667xRead23 : Source := (((Grid.page11264.price.slice 256 1).append 1 (Grid.page11776.price.slice 128 1)).append 2 (Grid.page12288.price.pull 2 0x30000))
private theorem q667xRead23Ok : q667xRead23.Valid 4 Sample.U :=
  (((Grid.verified11264.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified12288.2.pullFull 2 0x30000))
private def q667xRead24 : Source := (((Grid.page11776.price.slice 129 1).append 1 (Grid.page12288.price.pull 2 0x30201)).append 3 (Grid.page12800.price.slice 257 1))
private theorem q667xRead24Ok : q667xRead24.Valid 4 Sample.U :=
  (((Grid.verified11776.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified12288.2.pullFull 2 0x30201)).append (Grid.verified12800.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q667xRead25 : Source := (((Grid.page11264.price.slice 448 1).append 1 (Grid.page11776.price.slice 320 1)).append 2 ((Grid.page12288.price.slice 192 1).append 1 (Grid.page12800.price.slice 64 1)))
private theorem q667xRead25Ok : q667xRead25.Valid 4 Sample.U :=
  (((Grid.verified11264.2.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=320) (m:=1) (by decide +kernel))).append ((Grid.verified12288.2.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified12800.2.slice (i:=64) (m:=1) (by decide +kernel))))
private def q667xRead26 : Source := (((Grid.page11264.price.slice 449 1).append 1 (Grid.page11776.price.slice 321 1)).append 2 ((Grid.page12288.price.slice 193 1).append 1 (Grid.page12800.price.slice 65 1)))
private theorem q667xRead26Ok : q667xRead26.Valid 4 Sample.U :=
  (((Grid.verified11264.2.slice (i:=449) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=321) (m:=1) (by decide +kernel))).append ((Grid.verified12288.2.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.verified12800.2.slice (i:=65) (m:=1) (by decide +kernel))))
private def q667xRead27 : Source := (Grid.page0.discount.pull 4 0xcd6430f7b)
private theorem q667xRead27Ok : q667xRead27.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0xcd6430f7b)
private def q667xRead28 : Source := (Grid.page0.discount.pull 4 0x4c2612e97)
private theorem q667xRead28Ok : q667xRead28.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x4c2612e97)
private def q667xRead29 : Source := (Grid.aux256.psi.pull 4 0x62b158ac5)
private theorem q667xRead29Ok : q667xRead29.Valid 4 Sample.psi :=
  (Grid.certified256.psi.short 4 0x62b158ac5 (by decide +kernel))
private def q667xRead30 : Source := (Grid.aux256.psi.pull 4 0x633198cc6)
private theorem q667xRead30Ok : q667xRead30.Valid 4 Sample.psi :=
  (Grid.certified256.psi.short 4 0x633198cc6 (by decide +kernel))
private def q667xRead31 : Source := (Grid.aux256.psi.pull 4 0x349a4d269)
private theorem q667xRead31Ok : q667xRead31.Valid 4 Sample.psi :=
  (Grid.certified256.psi.short 4 0x349a4d269 (by decide +kernel))
private def q667xRead32 : Source := (Grid.aux512.psi.pull 4 0x160b0582c)
private theorem q667xRead32Ok : q667xRead32.Valid 4 Sample.psi :=
  (Grid.certified512.psi.short 4 0x160b0582c (by decide +kernel))
def q667xInput : Cubes := ⟨⟨⟨packedWord(4,39,288233468528164864,0x9000000000c000000000c000000000000000000),true⟩,⟨packedWord(4,39,288233571607379968,0x9000000000c000000000c000000000000000000),true⟩⟩,⟨⟨packedWord(4,0,288230422331200110,0x0),true⟩,⟨packedWord(4,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(4,0,288232683522228224,0x0),true⟩,⟨packedWord(4,0,288233086141857792,0x0),true⟩⟩,⟨⟨packedWord(4,0,288231338224386048,0x0),true⟩,⟨packedWord(4,0,288231475663339520,0x0),true⟩⟩⟩
def q667xLeaf : LeafData := ⟨⟨⟨q667xRead1,q667xRead2⟩,⟨⟨packedWord(4,30,288230397626548224,0xc00000020000000400000000000000),true⟩,⟨q667xRead3,q667xRead4⟩⟩,⟨⟨packedWord(4,34,288231935493275648,0xdc00000028000000058000000000000000),true⟩,⟨q667xRead5,q667xRead6⟩⟩,⟨packedWord(4,0,288250367272216656,0x0),packedWord(4,0,288256554999992461,0x0)⟩,⟨q667xRead7,q667xRead8⟩,⟨⟨q667xRead9,⟨q667xRead10,q667xRead11⟩⟩,⟨q667xRead12,⟨q667xRead13,q667xRead14⟩⟩⟩,⟨q667xRead15,q667xRead16⟩,⟨q667xRead17,q667xRead18⟩,⟨⟨packedWord(4,31,288231477902123497,0x6e597a45e728e66e51dd6e0),packedWord(4,32,288231478634460838,0x24a4165b50e48f8286599d51)⟩,⟨packedWord(4,38,288239817753283134,0x91757331d5945673a8b34b5019d8c000000000),packedWord(4,38,288242845796448904,0xa8a5afd781d52a6097c3d35d2392c000000000)⟩,⟨packedWord(4,0,288230822251422245,0x0),packedWord(4,0,288230900092626730,0x0)⟩,⟨packedWord(4,31,288231453778972333,0x479eabbd3c2dd7541a085b2),true⟩,⟨packedWord(4,0,288231596343996249,0x0),true⟩⟩⟩,⟨⟨q667xRead19,(some ⟨⟨q667xRead20,⟨q667xRead21,q667xRead22⟩⟩,⟨q667xRead10,q667xRead14⟩,⟨⟨q667xRead9,⟨q667xRead10,q667xRead11⟩⟩,⟨q667xRead12,⟨q667xRead13,q667xRead14⟩⟩⟩⟩)⟩,⟨⟨q667xRead23,q667xRead24⟩,⟨q667xRead25,q667xRead26⟩,q667xRead27,q667xRead28,⟨packedWord(4,34,288231522999395864,0x1227962e89916c035fc95e7b15),packedWord(4,35,288231527872747026,0x507867bbd53728d20c3347e54b)⟩,⟨packedWord(4,38,288232303606155677,0x93c029cf918bea52bb531aec13a24000000000),packedWord(4,38,288232303606831450,0x93c030e1458bea656d631aec38ab4000000000)⟩,⟨packedWord(4,38,288232356952523713,0x922ef507e18845a2948314bd37da4000000000),packedWord(4,38,288232356953237410,0x922efc353d8845b5991314bd5d998000000000)⟩⟩,⟨⟨packedWord(4,0,288230822251422245,0x0),packedWord(4,0,288230900092626730,0x0),packedWord(4,0,288230858048828944,0x0),packedWord(4,0,288230858048828945,0x0)⟩,⟨packedWord(4,0,288231344406956404,0x0),packedWord(4,0,288231386603407400,0x0),packedWord(4,0,288231366114880243,0x0),packedWord(4,0,288231366114880244,0x0)⟩,⟨packedWord(4,36,288231184421195372,0xd11ceca998ed48a3b4491b869f1000000000),packedWord(4,36,288231204045858409,0xc6d3bb93b880165ec745b9038e8000000000),packedWord(4,36,288231194345800710,0xcbfc083058b6e8251d476c9b1fe000000000),packedWord(4,36,288231194345800711,0xcbfc083058b6e8251d476c9b1fe000000000)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,35,288231333899396821,0xe8eb8a6f141b1184514d2e4cb0000000000),packedWord(4,35,288231362482769757,0xbe413e8d1074c68b39114c5803800000000),packedWord(4,35,288231348527277129,0xd35d603312439861bd2f0018a1000000000),packedWord(4,35,288231348527277130,0xd35d603312439861bd2f0018a1000000000)⟩⟩,⟨packedWord(4,38,288232303606155677,0x93c029cf918bea52bb531aec13a24000000000),packedWord(4,38,288232356953237410,0x922efc353d8845b5991314bd5d998000000000),packedWord(4,38,288232330322085665,0x93048367518a3b4f2363181ca9b9c000000000),packedWord(4,38,288232330322085666,0x93048367518a3b4f2363181ca9b9c000000000)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨⟨packedWord(4,0,288250367272216656,0x0),packedWord(4,0,288256554999992461,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q667xRead29,q667xRead30⟩,⟨q667xRead10,q667xRead14⟩,⟨⟨q667xRead9,⟨q667xRead10,q667xRead11⟩⟩,⟨q667xRead12,⟨q667xRead13,q667xRead14⟩⟩⟩,⟨q667xRead31,q667xRead32⟩,⟨packedWord(4,0,288231402821845760,0x0),packedWord(4,0,288231427920273881,0x0)⟩⟩,⟨packedWord(4,38,288232262795587738,0x94c105fccd8e2d6c26031e998fa18000000000),packedWord(4,38,288232335559696306,0x92d7374f9589cf5079f3175f13f1c000000000),packedWord(4,38,288232298489323756,0x93e111d4858c34a325431b6526524000000000),packedWord(4,38,288232298489323757,0x93e111d4858c34a325431b6526524000000000)⟩⟩)⟩
theorem q667xLeafValid : q667xLeaf.Valid 4 := ⟨⟨⟨q667xRead1Ok,q667xRead2Ok⟩,⟨q667xRead3Ok,q667xRead4Ok⟩,⟨q667xRead5Ok,q667xRead6Ok⟩,⟨q667xRead7Ok,q667xRead8Ok⟩,⟨⟨q667xRead9Ok,⟨q667xRead10Ok,q667xRead11Ok⟩⟩,⟨q667xRead12Ok,⟨q667xRead13Ok,q667xRead14Ok⟩⟩⟩,⟨q667xRead15Ok,q667xRead16Ok⟩,⟨q667xRead17Ok,q667xRead18Ok⟩⟩,⟨⟨q667xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q667xRead20Ok,⟨q667xRead21Ok,q667xRead22Ok⟩⟩,⟨q667xRead10Ok,q667xRead14Ok⟩,⟨⟨q667xRead9Ok,⟨q667xRead10Ok,q667xRead11Ok⟩⟩,⟨q667xRead12Ok,⟨q667xRead13Ok,q667xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q667xRead23Ok,q667xRead24Ok⟩,⟨q667xRead25Ok,q667xRead26Ok⟩,q667xRead27Ok,q667xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q667xRead29Ok,q667xRead30Ok⟩,⟨q667xRead10Ok,q667xRead14Ok⟩,⟨⟨q667xRead9Ok,⟨q667xRead10Ok,q667xRead11Ok⟩⟩,⟨q667xRead12Ok,⟨q667xRead13Ok,q667xRead14Ok⟩⟩⟩,⟨q667xRead31Ok,q667xRead32Ok⟩⟩)⟩
theorem q667xCheck : Mixed.Crossing.direct q667xLeaf 4 pMidFive .long q667xInput = true := by decide +kernel
theorem q667xDone  : Solved pMidFive .long 1 4 q667xInput := Mixed.Crossing.direct_sound q667xLeafValid q667xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
