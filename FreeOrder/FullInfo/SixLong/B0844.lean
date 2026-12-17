import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q844xRead1 : Source := (((Grid.page11264.discount.slice 256 1).append 1 (Grid.page11776.discount.slice 128 1)).append 2 ((Grid.page12288.discount.pull 2 0x30000).append 2 (Grid.page12800.discount.slice 256 1)))
private theorem q844xRead1Ok : q844xRead1.Valid 5 Sample.v :=
  (((Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.pullFull 2 0x30000).append (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel))))
private def q844xRead2 : Source := (((Grid.page11776.discount.slice 128 1).append 1 (Grid.page12288.discount.pull 2 0x30000)).append 3 ((Grid.page12800.discount.slice 256 1).append 1 (Grid.page13312.discount.slice 128 1)))
private theorem q844xRead2Ok : q844xRead2.Valid 5 Sample.v :=
  (((Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 2 0x30000)).append ((Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=128) (m:=1) (by decide +kernel))))
private def q844xRead3 : Source := (Grid.page0.discount.slice 108 5)
private theorem q844xRead3Ok : q844xRead3.Valid 5 Sample.v :=
  (Grid.verified0.1.slice (i:=108) (m:=5) (by decide +kernel))
private def q844xRead4 : Source := (Grid.page0.discount.slice 109 5)
private theorem q844xRead4Ok : q844xRead4.Valid 5 Sample.v :=
  (Grid.verified0.1.slice (i:=109) (m:=5) (by decide +kernel))
private def q844xRead5 : Source := (Grid.page5120.discount.pull 5 0x13193c6e18fb)
private theorem q844xRead5Ok : q844xRead5.Valid 5 Sample.v :=
  (Grid.verified5120.1.pullFull 5 0x13193c6e18fb)
private def q844xRead6 : Source := (Grid.page5120.discount.pull 5 0x132944721afc)
private theorem q844xRead6Ok : q844xRead6.Valid 5 Sample.v :=
  (Grid.verified5120.1.pullFull 5 0x132944721afc)
private def q844xRead7 : Source := (((Grid.page10752.discount.pull 2 0x38e47).append 2 (Grid.page11264.discount.slice 327 1)).append 3 ((Grid.page11776.discount.slice 199 1).append 1 (Grid.page12288.discount.slice 71 1)))
private theorem q844xRead7Ok : q844xRead7.Valid 5 Sample.v :=
  (((Grid.verified10752.1.pullFull 2 0x38e47).append (Grid.verified11264.1.slice (i:=327) (m:=1) (by decide +kernel))).append ((Grid.verified11776.1.slice (i:=199) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=71) (m:=1) (by decide +kernel))))
private def q844xRead8 : Source := (((Grid.page11264.discount.slice 167 1).append 1 (Grid.page11776.discount.pull 2 0x34e27)).append 3 ((Grid.page12288.discount.slice 295 1).append 1 (Grid.page12800.discount.slice 167 1)))
private theorem q844xRead8Ok : q844xRead8.Valid 5 Sample.v :=
  (((Grid.verified11264.1.slice (i:=167) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.pullFull 2 0x34e27)).append ((Grid.verified12288.1.slice (i:=295) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.slice (i:=167) (m:=1) (by decide +kernel))))
private def q844xRead9 : Source := (Grid.aux256.phi.pull 5 0xd86c361b0d8)
private theorem q844xRead9Ok : q844xRead9.Valid 5 Sample.phi :=
  (Grid.certified256.phi.short 5 0xd86c361b0d8 (by decide +kernel))
private def q844xRead10 : Source := (Grid.aux256.dphi.pull 5 0xd86c361b0d8)
private theorem q844xRead10Ok : q844xRead10.Valid 5 Sample.dphi :=
  (Grid.certified256.dphi.short 5 0xd86c361b0d8 (by decide +kernel))
private def q844xRead11 : Source := (Grid.aux256.dphi.pull 5 0xd96cb65b2d9)
private theorem q844xRead11Ok : q844xRead11.Valid 5 Sample.dphi :=
  (Grid.certified256.dphi.short 5 0xd96cb65b2d9 (by decide +kernel))
private def q844xRead12 : Source := (Grid.aux512.phi.pull 5 0xb85c2e170b8)
private theorem q844xRead12Ok : q844xRead12.Valid 5 Sample.phi :=
  (Grid.certified512.phi.short 5 0xb85c2e170b8 (by decide +kernel))
private def q844xRead13 : Source := (Grid.aux512.dphi.pull 5 0xb85c2e170b8)
private theorem q844xRead13Ok : q844xRead13.Valid 5 Sample.dphi :=
  (Grid.certified512.dphi.short 5 0xb85c2e170b8 (by decide +kernel))
private def q844xRead14 : Source := (Grid.aux512.dphi.pull 5 0xb95cae572b9)
private theorem q844xRead14Ok : q844xRead14.Valid 5 Sample.dphi :=
  (Grid.certified512.dphi.short 5 0xb95cae572b9 (by decide +kernel))
private def q844xRead15 : Source := (Grid.aux256.sinc.pull 5 0xd86c361b0d8)
private theorem q844xRead15Ok : q844xRead15.Valid 5 Sample.sinc :=
  (Grid.certified256.sinc.short 5 0xd86c361b0d8 (by decide +kernel))
private def q844xRead16 : Source := (Grid.aux512.sinc.pull 5 0xb95cae572b9)
private theorem q844xRead16Ok : q844xRead16.Valid 5 Sample.sinc :=
  (Grid.certified512.sinc.short 5 0xb95cae572b9 (by decide +kernel))
private def q844xRead17 : Source := (Grid.aux256.th.pull 5 0xd86c361b0d8)
private theorem q844xRead17Ok : q844xRead17.Valid 5 Sample.th :=
  (Grid.certified256.th.short 5 0xd86c361b0d8 (by decide +kernel))
private def q844xRead18 : Source := (Grid.aux512.th.pull 5 0xb95cae572b9)
private theorem q844xRead18Ok : q844xRead18.Valid 5 Sample.th :=
  (Grid.certified512.th.short 5 0xb95cae572b9 (by decide +kernel))
private def q844xRead19 : Source := (((Grid.page11264.discount.slice 448 1).append 1 (Grid.page11776.discount.slice 320 1)).append 2 ((Grid.page12288.discount.slice 192 1).append 1 (Grid.page12800.discount.pull 2 0x38040)))
private theorem q844xRead19Ok : q844xRead19.Valid 5 Sample.v :=
  (((Grid.verified11264.1.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=320) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.pullFull 2 0x38040)))
private def q844xRead20 : Source := (Grid.aux512.phi.pull 5 0x432190c8643)
private theorem q844xRead20Ok : q844xRead20.Valid 5 Sample.phi :=
  (Grid.certified512.phi.short 5 0x432190c8643 (by decide +kernel))
private def q844xRead21 : Source := (Grid.aux512.dphi.pull 5 0x432190c8643)
private theorem q844xRead21Ok : q844xRead21.Valid 5 Sample.dphi :=
  (Grid.certified512.dphi.short 5 0x432190c8643 (by decide +kernel))
private def q844xRead22 : Source := (Grid.aux512.dphi.pull 5 0x44221108844)
private theorem q844xRead22Ok : q844xRead22.Valid 5 Sample.dphi :=
  (Grid.certified512.dphi.short 5 0x44221108844 (by decide +kernel))
private def q844xRead23 : Source := (((Grid.page11264.price.slice 256 1).append 1 (Grid.page11776.price.slice 128 1)).append 2 ((Grid.page12288.price.pull 2 0x30000).append 2 (Grid.page12800.price.slice 256 1)))
private theorem q844xRead23Ok : q844xRead23.Valid 5 Sample.U :=
  (((Grid.verified11264.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=128) (m:=1) (by decide +kernel))).append ((Grid.verified12288.2.pullFull 2 0x30000).append (Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel))))
private def q844xRead24 : Source := (((Grid.page11776.price.slice 129 1).append 1 (Grid.page12288.price.pull 2 0x30201)).append 3 ((Grid.page12800.price.slice 257 1).append 1 (Grid.page13312.price.slice 129 1)))
private theorem q844xRead24Ok : q844xRead24.Valid 5 Sample.U :=
  (((Grid.verified11776.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified12288.2.pullFull 2 0x30201)).append ((Grid.verified12800.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified13312.2.slice (i:=129) (m:=1) (by decide +kernel))))
private def q844xRead25 : Source := (((Grid.page11264.price.slice 448 1).append 1 (Grid.page11776.price.slice 320 1)).append 2 ((Grid.page12288.price.slice 192 1).append 1 (Grid.page12800.price.pull 2 0x38040)))
private theorem q844xRead25Ok : q844xRead25.Valid 5 Sample.U :=
  (((Grid.verified11264.2.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=320) (m:=1) (by decide +kernel))).append ((Grid.verified12288.2.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified12800.2.pullFull 2 0x38040)))
private def q844xRead26 : Source := (((Grid.page11264.price.slice 449 1).append 1 (Grid.page11776.price.slice 321 1)).append 2 ((Grid.page12288.price.slice 193 1).append 1 (Grid.page12800.price.pull 2 0x38241)))
private theorem q844xRead26Ok : q844xRead26.Valid 5 Sample.U :=
  (((Grid.verified11264.2.slice (i:=449) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=321) (m:=1) (by decide +kernel))).append ((Grid.verified12288.2.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.verified12800.2.pullFull 2 0x38241)))
private def q844xRead27 : Source := ((Grid.page0.discount.pull 3 0x7dbd5dc).append 3 (Grid.page512.discount.pull 2 0x1c02))
private theorem q844xRead27Ok : q844xRead27.Valid 5 Sample.v :=
  ((Grid.verified0.1.pullFull 3 0x7dbd5dc).append (Grid.verified512.1.pullFull 2 0x1c02))
private def q844xRead28 : Source := (Grid.page0.discount.slice 197 5)
private theorem q844xRead28Ok : q844xRead28.Valid 5 Sample.v :=
  (Grid.verified0.1.slice (i:=197) (m:=5) (by decide +kernel))
private def q844xRead29 : Source := (Grid.aux512.psi.pull 5 0x432190c8643)
private theorem q844xRead29Ok : q844xRead29.Valid 5 Sample.psi :=
  (Grid.certified512.psi.short 5 0x432190c8643 (by decide +kernel))
private def q844xRead30 : Source := (Grid.aux512.psi.pull 5 0x44221108844)
private theorem q844xRead30Ok : q844xRead30.Valid 5 Sample.psi :=
  (Grid.certified512.psi.short 5 0x44221108844 (by decide +kernel))
private def q844xRead31 : Source := (Grid.aux256.psi.pull 5 0xd86c361b0d8)
private theorem q844xRead31Ok : q844xRead31.Valid 5 Sample.psi :=
  (Grid.certified256.psi.short 5 0xd86c361b0d8 (by decide +kernel))
private def q844xRead32 : Source := (Grid.aux512.psi.pull 5 0xb95cae572b9)
private theorem q844xRead32Ok : q844xRead32.Valid 5 Sample.psi :=
  (Grid.certified512.psi.short 5 0xb95cae572b9 (by decide +kernel))
def q844xInput : Cubes := ⟨⟨⟨packedWord(5,39,288233468528164864,0x60000000009000000000c000000000c000000000000000000),true⟩,⟨packedWord(5,39,288233571607379968,0x60000000009000000000c000000000c000000000000000000),true⟩⟩,⟨⟨packedWord(5,0,288230436624851271,0x0),true⟩,⟨packedWord(5,0,288230452018014061,0x0),true⟩⟩,⟨⟨packedWord(5,0,288232683522228224,0x0),true⟩,⟨packedWord(5,0,288233086141857792,0x0),true⟩⟩,⟨⟨packedWord(5,0,288231338224386048,0x0),true⟩,⟨packedWord(5,0,288231475663339520,0x0),true⟩⟩⟩
def q844xLeaf : LeafData := ⟨⟨⟨q844xRead1,q844xRead2⟩,⟨⟨packedWord(5,31,288230405142740992,0x400000006000000080000000800000000000000),true⟩,⟨q844xRead3,q844xRead4⟩⟩,⟨⟨packedWord(5,34,288231817918545920,0x360000000b000000020000000044000000000000000),true⟩,⟨q844xRead5,q844xRead6⟩⟩,⟨packedWord(5,0,288246311102838836,0x0),packedWord(5,0,288250367272216987,0x0)⟩,⟨q844xRead7,q844xRead8⟩,⟨⟨q844xRead9,⟨q844xRead10,q844xRead11⟩⟩,⟨q844xRead12,⟨q844xRead13,q844xRead14⟩⟩⟩,⟨q844xRead15,q844xRead16⟩,⟨q844xRead17,q844xRead18⟩,⟨⟨packedWord(5,32,288231477622941824,0x1823c8f73548140a5877b94282f5dcf7),packedWord(5,32,288231478301679028,0x20866e9e47cd00f2773d220db08d14d4)⟩,⟨packedWord(5,38,288237909873575839,0x2669ba0374780f6f942d4db298d8a2b7e4ce5c8000000000),packedWord(5,38,288239914972409490,0x2a652e1048849c534c6d70e528ee630202c5748000000000)⟩,⟨packedWord(5,0,288230822251422245,0x0),packedWord(5,0,288230900092626730,0x0)⟩,⟨packedWord(5,31,288231446280786123,0x1f9385da8b643569cee362355a74294),true⟩,⟨packedWord(5,0,288231596064173853,0x0),true⟩⟩⟩,⟨⟨q844xRead19,(some ⟨⟨q844xRead20,⟨q844xRead21,q844xRead22⟩⟩,⟨q844xRead10,q844xRead14⟩,⟨⟨q844xRead9,⟨q844xRead10,q844xRead11⟩⟩,⟨q844xRead12,⟨q844xRead13,q844xRead14⟩⟩⟩⟩)⟩,⟨⟨q844xRead23,q844xRead24⟩,⟨q844xRead25,q844xRead26⟩,q844xRead27,q844xRead28,⟨packedWord(5,35,288231518597895376,0x20cb322908a34bd0c1b55a490fccfb80c5d),packedWord(5,35,288231522999398972,0x244f2c7ac9916c0b15e4af3f0bd55c14921)⟩,⟨packedWord(5,38,288232303606155677,0x30f76d8b8093c029cf918bea52bb531aec13a24000000000),packedWord(5,38,288232303606831450,0x30f76feafb93c030e1458bea656d631aec38ab4000000000)⟩,⟨packedWord(5,38,288232356952523713,0x3061216106922ef507e18845a2948314bd37da4000000000),packedWord(5,38,288232356953237410,0x306123c89b922efc353d8845b5991314bd5d998000000000)⟩⟩,⟨⟨packedWord(5,0,288230822251422245,0x0),packedWord(5,0,288230900092626730,0x0),packedWord(5,0,288230858048828944,0x0),packedWord(5,0,288230858048828945,0x0)⟩,⟨packedWord(5,0,288231315852394926,0x0),packedWord(5,0,288231361889689547,0x0),packedWord(5,0,288231339400988072,0x0),packedWord(5,0,288231339400988073,0x0)⟩,⟨packedWord(5,37,288231184421195372,0x10fef42636688e7654ca3b5228ed092370d3e2000000000),packedWord(5,37,288231204045858409,0x10232836336369ddc9da200597b1c8b72071d0000000000),packedWord(5,37,288231194345800710,0x10913d0dd465fe04182a2dba094748ed9363fc000000000),packedWord(5,37,288231194345800711,0x10913d0dd465fe04182a2dba094748ed9363fc000000000)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,36,288231333899396821,0x95e5a378e7475c5378506c4611429a5c9960000000000),packedWord(5,35,288231362482769757,0x7a35cd983be413e8d1074c68b39114c5803800000000),packedWord(5,36,288231348527277129,0x87e4dd3cf69aeb0198490e6186f25e003142000000000),packedWord(5,36,288231348527277130,0x87e4dd3cf69aeb0198490e6186f25e003142000000000)⟩⟩,⟨packedWord(5,38,288232303606155677,0x30f76d8b8093c029cf918bea52bb531aec13a24000000000),packedWord(5,38,288232356953237410,0x306123c89b922efc353d8845b5991314bd5d998000000000),packedWord(5,38,288232330322085665,0x30b07c42db93048367518a3b4f2363181ca9b9c000000000),packedWord(5,38,288232330322085666,0x30b07c42db93048367518a3b4f2363181ca9b9c000000000)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨⟨packedWord(5,0,288246311102838836,0x0),packedWord(5,0,288250367272216987,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q844xRead29,q844xRead30⟩,⟨q844xRead10,q844xRead14⟩,⟨⟨q844xRead9,⟨q844xRead10,q844xRead11⟩⟩,⟨q844xRead12,⟨q844xRead13,q844xRead14⟩⟩⟩,⟨q844xRead31,q844xRead32⟩,⟨packedWord(5,0,288231384817435863,0x0),packedWord(5,0,288231413431012237,0x0)⟩⟩,⟨packedWord(5,38,288232252594276078,0x316e1b755e94f3a4b3218e991a8bb31f393dad8000000000),packedWord(5,38,288232327902817067,0x30b56e50109310d5a5e18a553eb3e3184253f90000000000),packedWord(5,38,288232289507808663,0x31195a808a94186e097d8cb09387231c2c7e8f4000000000),packedWord(5,38,288232289507808664,0x31195a808a94186e097d8cb09387231c2c7e8f4000000000)⟩⟩)⟩
theorem q844xLeafValid : q844xLeaf.Valid 5 := ⟨⟨⟨q844xRead1Ok,q844xRead2Ok⟩,⟨q844xRead3Ok,q844xRead4Ok⟩,⟨q844xRead5Ok,q844xRead6Ok⟩,⟨q844xRead7Ok,q844xRead8Ok⟩,⟨⟨q844xRead9Ok,⟨q844xRead10Ok,q844xRead11Ok⟩⟩,⟨q844xRead12Ok,⟨q844xRead13Ok,q844xRead14Ok⟩⟩⟩,⟨q844xRead15Ok,q844xRead16Ok⟩,⟨q844xRead17Ok,q844xRead18Ok⟩⟩,⟨⟨q844xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q844xRead20Ok,⟨q844xRead21Ok,q844xRead22Ok⟩⟩,⟨q844xRead10Ok,q844xRead14Ok⟩,⟨⟨q844xRead9Ok,⟨q844xRead10Ok,q844xRead11Ok⟩⟩,⟨q844xRead12Ok,⟨q844xRead13Ok,q844xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q844xRead23Ok,q844xRead24Ok⟩,⟨q844xRead25Ok,q844xRead26Ok⟩,q844xRead27Ok,q844xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q844xRead29Ok,q844xRead30Ok⟩,⟨q844xRead10Ok,q844xRead14Ok⟩,⟨⟨q844xRead9Ok,⟨q844xRead10Ok,q844xRead11Ok⟩⟩,⟨q844xRead12Ok,⟨q844xRead13Ok,q844xRead14Ok⟩⟩⟩,⟨q844xRead31Ok,q844xRead32Ok⟩⟩)⟩
theorem q844xCheck : Mixed.Crossing.direct q844xLeaf 5 pMidSix .long q844xInput = true := by decide +kernel
theorem q844xDone  : Solved pMidSix .long 1 5 q844xInput := Mixed.Crossing.direct_sound q844xLeafValid q844xCheck
end FreeOrder.FullInfo.Packed.GenSixLong
