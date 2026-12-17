import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q89xRead1 : Source := (Grid.page2560.discount.pull 7 0x20d050041102808)
private theorem q89xRead1Ok : q89xRead1.Valid 7 Sample.v :=
  (Grid.verified2560.1.pullFull 7 0x20d050041102808)
private def q89xRead2 : Source := (Grid.page2560.discount.pull 7 0x80e85c101404014)
private theorem q89xRead2Ok : q89xRead2.Valid 7 Sample.v :=
  (Grid.verified2560.1.pullFull 7 0x80e85c101404014)
private def q89xRead3 : Source := (Grid.page0.discount.pull 7 0x0)
private theorem q89xRead3Ok : q89xRead3.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x0)
private def q89xRead4 : Source := (Grid.page0.discount.pull 7 0x40201008040201)
private theorem q89xRead4Ok : q89xRead4.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x40201008040201)
private def q89xRead5 : Source := (Grid.page1536.discount.append 512 Grid.page2048.discount)
private theorem q89xRead5Ok : q89xRead5.Valid 1024 Sample.v := (Grid.verified1536.1.append Grid.verified2048.1)
private def q89xRead6 : Source := (q89xRead5.block 7 0x1f2023b022901f2022001fb01f2)
private theorem q89xRead6Ok : q89xRead6.Valid 7 Sample.v := (q89xRead5Ok.block (m:=7) (code:=0x1f2023b022901f2022001fb01f2) (by decide +kernel))
private def q89xRead7 : Source := (q89xRead5.block 7 0x1f3023c022a01f3022101fc01f3)
private theorem q89xRead7Ok : q89xRead7.Valid 7 Sample.v := (q89xRead5Ok.block (m:=7) (code:=0x1f3023c022a01f3022101fc01f3) (by decide +kernel))
private def q89xRead8 : Source := (((Grid.page2048.discount.pull 5 0x1f2d5f9b6fab).append 5 (Grid.page2560.discount.slice 11 1)).append 6 (Grid.page2048.discount.slice 426 1))
private theorem q89xRead8Ok : q89xRead8.Valid 7 Sample.v :=
  (((Grid.verified2048.1.pullFull 5 0x1f2d5f9b6fab).append (Grid.verified2560.1.slice (i:=11) (m:=1) (by decide +kernel))).append (Grid.verified2048.1.slice (i:=426) (m:=1) (by decide +kernel)))
private def q89xRead9 : Source := (((Grid.page2048.discount.pull 4 0xe4fef9bc1).append 4 (Grid.page2560.discount.pull 2 0x4203)).append 6 (Grid.page2048.discount.slice 455 1))
private theorem q89xRead9Ok : q89xRead9.Valid 7 Sample.v :=
  (((Grid.verified2048.1.pullFull 4 0xe4fef9bc1).append (Grid.verified2560.1.pullFull 2 0x4203)).append (Grid.verified2048.1.slice (i:=455) (m:=1) (by decide +kernel)))
private def q89xRead10 : Source := (Grid.aux0.phi.pull 7 0x160a4582b150a452)
private theorem q89xRead10Ok : q89xRead10.Valid 7 Sample.phi :=
  (Grid.certified0.phi.short 7 0x160a4582b150a452 (by decide +kernel))
private def q89xRead11 : Source := (Grid.aux0.dphi.pull 7 0x160a4582b150a452)
private theorem q89xRead11Ok : q89xRead11.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x160a4582b150a452 (by decide +kernel))
private def q89xRead12 : Source := (Grid.aux0.dphi.pull 7 0x164a6592b954a653)
private theorem q89xRead12Ok : q89xRead12.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x164a6592b954a653 (by decide +kernel))
private def q89xRead13 : Source := (Grid.aux0.phi.pull 7 0x174b85d2e174b85c)
private theorem q89xRead13Ok : q89xRead13.Valid 7 Sample.phi :=
  (Grid.certified0.phi.short 7 0x174b85d2e174b85c (by decide +kernel))
private def q89xRead14 : Source := (Grid.aux0.dphi.pull 7 0x174b85d2e174b85c)
private theorem q89xRead14Ok : q89xRead14.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x174b85d2e174b85c (by decide +kernel))
private def q89xRead15 : Source := (Grid.aux0.dphi.pull 7 0x178ba5e2e978ba5d)
private theorem q89xRead15Ok : q89xRead15.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x178ba5e2e978ba5d (by decide +kernel))
private def q89xRead16 : Source := (Grid.aux0.sinc.pull 7 0x160a4582b150a452)
private theorem q89xRead16Ok : q89xRead16.Valid 7 Sample.sinc :=
  (Grid.certified0.sinc.short 7 0x160a4582b150a452 (by decide +kernel))
private def q89xRead17 : Source := (Grid.aux0.sinc.pull 7 0x178ba5e2e978ba5d)
private theorem q89xRead17Ok : q89xRead17.Valid 7 Sample.sinc :=
  (Grid.certified0.sinc.short 7 0x178ba5e2e978ba5d (by decide +kernel))
private def q89xRead18 : Source := (Grid.aux0.th.pull 7 0x160a4582b150a452)
private theorem q89xRead18Ok : q89xRead18.Valid 7 Sample.th :=
  (Grid.certified0.th.short 7 0x160a4582b150a452 (by decide +kernel))
private def q89xRead19 : Source := (Grid.aux0.th.pull 7 0x178ba5e2e978ba5d)
private theorem q89xRead19Ok : q89xRead19.Valid 7 Sample.th :=
  (Grid.certified0.th.short 7 0x178ba5e2e978ba5d (by decide +kernel))
private def q89xRead20 : Source := (Grid.page2560.discount.pull 7 0x50dc560a128340e)
private theorem q89xRead20Ok : q89xRead20.Valid 7 Sample.v :=
  (Grid.verified2560.1.pullFull 7 0x50dc560a128340e)
private def q89xRead21 : Source := (Grid.aux0.phi.pull 7 0x168ae5a2c964ae57)
private theorem q89xRead21Ok : q89xRead21.Valid 7 Sample.phi :=
  (Grid.certified0.phi.short 7 0x168ae5a2c964ae57 (by decide +kernel))
private def q89xRead22 : Source := (Grid.aux0.dphi.pull 7 0x168ae5a2c964ae57)
private theorem q89xRead22Ok : q89xRead22.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x168ae5a2c964ae57 (by decide +kernel))
private def q89xRead23 : Source := (Grid.aux0.dphi.pull 7 0x16cb05b2d168b058)
private theorem q89xRead23Ok : q89xRead23.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x16cb05b2d168b058 (by decide +kernel))
private def q89xRead24 : Source := (Grid.page2560.price.pull 7 0x20d050041102808)
private theorem q89xRead24Ok : q89xRead24.Valid 7 Sample.U :=
  (Grid.verified2560.2.pullFull 7 0x20d050041102808)
private def q89xRead25 : Source := (Grid.page2560.price.pull 7 0x84ea5d109444215)
private theorem q89xRead25Ok : q89xRead25.Valid 7 Sample.U :=
  (Grid.verified2560.2.pullFull 7 0x84ea5d109444215)
private def q89xRead26 : Source := (Grid.page2560.price.pull 7 0x50dc560a128340e)
private theorem q89xRead26Ok : q89xRead26.Valid 7 Sample.U :=
  (Grid.verified2560.2.pullFull 7 0x50dc560a128340e)
private def q89xRead27 : Source := (Grid.page2560.price.pull 7 0x54de570a92c360f)
private theorem q89xRead27Ok : q89xRead27.Valid 7 Sample.U :=
  (Grid.verified2560.2.pullFull 7 0x54de570a92c360f)
private def q89xRead28 : Source := (Grid.page0.discount.pull 7 0x8844231088c4221)
private theorem q89xRead28Ok : q89xRead28.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x8844231088c4221)
private def q89xRead29 : Source := (Grid.page0.discount.pull 7 0x783a1f0f0783a1d)
private theorem q89xRead29Ok : q89xRead29.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x783a1f0f0783a1d)
private def q89xRead30 : Source := (Grid.page0.discount.pull 7 0x160a4582b150a452)
private theorem q89xRead30Ok : q89xRead30.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x160a4582b150a452)
private def q89xRead31 : Source := (Grid.page0.discount.pull 7 0x174b85d2e174b85c)
private theorem q89xRead31Ok : q89xRead31.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x174b85d2e174b85c)
private def q89xRead32 : Source := (Grid.page0.discount.pull 7 0x1f0f07d3d1e8f077)
private theorem q89xRead32Ok : q89xRead32.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x1f0f07d3d1e8f077)
private def q89xRead33 : Source := (Grid.page0.discount.pull 7 0x1e0e4793b1d0e271)
private theorem q89xRead33Ok : q89xRead33.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x1e0e4793b1d0e271)
private def q89xRead34 : Source := (Grid.page0.discount.pull 7 0x200fe813f204fc7e)
private theorem q89xRead34Ok : q89xRead34.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x200fe813f204fc7e)
private def q89xRead35 : Source := (Grid.page0.discount.pull 7 0x168ae5a2c964ae57)
private theorem q89xRead35Ok : q89xRead35.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x168ae5a2c964ae57)
private def q89xRead36 : Source := (((Grid.page2048.discount.pull 5 0x1fbdd7c385b6).append 5 (Grid.page2560.discount.slice 22 1)).append 6 (Grid.page2048.discount.slice 441 1))
private theorem q89xRead36Ok : q89xRead36.Valid 7 Sample.v :=
  (((Grid.verified2048.1.pullFull 5 0x1fbdd7c385b6).append (Grid.verified2560.1.slice (i:=22) (m:=1) (by decide +kernel))).append (Grid.verified2048.1.slice (i:=441) (m:=1) (by decide +kernel)))
def q89xInput : Cubes := ⟨⟨⟨packedWord(7,35,288231065493962752,0x300000000480000000000000000f0000000060000000000000000),true⟩,⟨packedWord(7,35,288231068715188224,0x30000000300000000480000000180000000f0000000060000000000000000),true⟩⟩,⟨⟨packedWord(7,33,288230460814107082,0x4189374bc000000010624dd2f83126e978000000000000000000000000),true⟩,⟨packedWord(7,0,288230469610200105,0x0),true⟩⟩,⟨⟨packedWord(7,33,288230663914520576,0x4000000000000000100000000000000006000000000000000000000000),true⟩,⟨packedWord(7,33,288230668209487872,0x4000000000000000100000000000000004000000000000000000000000),true⟩⟩,⟨⟨packedWord(7,35,288230874367918080,0x20000000020000000000000000080000000080000000100000000),true⟩,⟨packedWord(7,35,288230878662885376,0xc0000000280000000300000000000000000c0000000080000000100000000),true⟩⟩⟩
def q89xLeaf : LeafData := ⟨⟨⟨q89xRead1,q89xRead2⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨q89xRead3,q89xRead4⟩⟩,⟨⟨packedWord(7,35,288230922149429248,0x248000000370000000000000000b8000000048000000000000000),true⟩,⟨q89xRead6,q89xRead7⟩⟩,⟨packedWord(7,0,288243311582626750,0x0),packedWord(7,40,288243950369338739,0xa42e769eff00000000000000000000a42e769effa42e769effa42e769eff)⟩,⟨q89xRead8,q89xRead9⟩,⟨⟨q89xRead10,⟨q89xRead11,q89xRead12⟩⟩,⟨q89xRead13,⟨q89xRead14,q89xRead15⟩⟩⟩,⟨q89xRead16,q89xRead17⟩,⟨q89xRead18,q89xRead19⟩,⟨⟨packedWord(7,35,288231907211723950,0x19788e0acc0000000020c267274c8b3e38f6a840fc6eefa5985dc6d7f1a946),packedWord(7,35,288231913710302232,0x1c5344540c000000001c932d076df4c7f7f4a9487f313094f4eed6fa63fbfa)⟩,⟨packedWord(7,37,288238739952024429,0x209a4b5fb8c10ffd15001d3f95d7a83d2846f447ccb817203a7f2baf),packedWord(7,39,288239175456204791,0x3d7a3b95738a88a027fc0074bc5977cff1b1e48f5bb1ab0d5693d9b7cf3)⟩,⟨packedWord(7,36,288234455499200304,0xdf7b4ec93000000000df7b4ec93000000000df7b4ec93df7b4ec93),packedWord(7,37,288234485275459345,0x1c239d12cead6b1fe0c708e744b3ab5ac7f830000000002ad6b1fe0d56b58ff06)⟩,⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨packedWord(7,32,288230776844316370,0xaef31991000a341caef3199100000000aefd9f72000a341c000a341c),true⟩⟩⟩,⟨⟨q89xRead20,(some ⟨⟨q89xRead21,⟨q89xRead22,q89xRead23⟩⟩,⟨q89xRead11,q89xRead15⟩,⟨⟨q89xRead10,⟨q89xRead11,q89xRead12⟩⟩,⟨q89xRead13,⟨q89xRead14,q89xRead15⟩⟩⟩⟩)⟩,⟨⟨q89xRead24,q89xRead25⟩,⟨q89xRead26,q89xRead27⟩,q89xRead28,q89xRead29,⟨packedWord(7,36,288232668306566621,0xc45230db300000000036c77e674c45230db3528e33fe8c45230db3e1723b59d),packedWord(7,36,288232675624672943,0xe3973323c000000000374b25861e3973323c535509865c62f2d196e3973323c)⟩,⟨packedWord(7,33,288231284362270224,0x2c76aa25f09e73b3a00000000374e0d0d457e64c3c00000000),packedWord(7,33,288231284362420264,0x2c76ab1d309e740ff00000000374e0e40857e64e2400000000)⟩,⟨packedWord(7,33,288231285099634287,0xb0637706c9c230ad0ac87afe160c6ee0b77d057e05831bb8200000000),packedWord(7,33,288231285099784571,0xb0637ad6c9c240310ac880c9160c6f5ab77d06b285831bd6a00000000)⟩⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,29,288231451037537304,0x299b1c200000000a66c7080000000299b1c214cd8e10),packedWord(7,31,288231452504927366,0x2ade02550000000027c17614e557b5e2ade025555bc04aa),packedWord(7,30,288231451774842222,0xd5d0bee00000000515d61f1c9dbc4ad5d0bee35742fb8),packedWord(7,30,288231451774842223,0xd5d0bee00000000515d61f1c9dbc4ad5d0bee35742fb8)⟩,⟨packedWord(7,33,288230637610126456,0x2303671b2d1c27e00000000002baaa5c2045a7249a00000000),packedWord(7,33,288230638194420033,0x8b8502063110ee06d21478001170a040abbbbb01045c2810200000000),packedWord(7,33,288230637902161144,0x45adfc2e30a3b39ad1eb7c6108b5bf85abb330aa445b4d33e00000000),packedWord(7,33,288230637902161145,0x45adfc2e30a3b39ad1eb7c6108b5bf85abb330aa445b4d33e00000000)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,33,288231337273203666,0x21cc23f067dea4d62345864721a42da4e8fb1fc02c68b0c8e4),packedWord(7,32,288231339729180365,0xf77f7ac06770cfaa689c63a51f23ae4a689c63a55404486d),packedWord(7,33,288231338502707487,0x205baf5b4729aa08534535b4691018d2ece60621825e476e47),packedWord(7,33,288231338502707488,0x205baf5b4729aa08534535b4691018d2ece60621825e476e47)⟩⟩,⟨packedWord(7,33,288231284362270224,0x2c76aa25f09e73b3a00000000374e0d0d457e64c3c00000000),packedWord(7,33,288231285099784571,0xb0637ad6c9c240310ac880c9160c6f5ab77d06b285831bd6a00000000),packedWord(7,33,288231284730718058,0x57f92daac89694e50a57eb730aff25b537658caf4580c096200000000),packedWord(7,33,288231284730718059,0x57f92daac89694e50a57eb730aff25b537658caf4580c096200000000)⟩,⟨packedWord(7,39,288238012275844125,0x2276cfbbe89f87637d0b344ab837ce68f1240e44fb832ae929a255c1be7),packedWord(7,39,288238170106061392,0x209f5bde801ac71a802c362b56f7501ff49761a8d8ad5bdd415b25fce6d),packedWord(7,39,288238090581822949,0x218d4ec8681d2d2834c035382c7f9c44dfa7f1ccea40ffa6b17f10cde11),packedWord(7,39,288238090581822950,0x218d4ec8681d2d2834c035382c7f9c44dfa7f1ccea40ffa6b17f10cde11)⟩,⟨⟨packedWord(7,0,288243311582626750,0x0),packedWord(7,40,288243950369338739,0xa42e769eff00000000000000000000a42e769effa42e769effa42e769eff),packedWord(7,39,288243623279757297,0x26140776c08000000000000000000130a03bb6066140776c0cc280eed81),packedWord(7,39,288243623279757298,0x26140776c08000000000000000000130a03bb6066140776c0cc280eed81)⟩,⟨packedWord(7,0,288231475663339520,0x0),packedWord(7,0,288231475663339520,0x0),packedWord(7,0,288231475663339520,0x0),packedWord(7,0,288231475663339520,0x0)⟩,packedWord(7,39,288238012275844125,0x2276cfbbe89f87637d0b344ab837ce68f1240e44fb832ae929a255c1be7),packedWord(7,39,288238170106061392,0x209f5bde801ac71a802c362b56f7501ff49761a8d8ad5bdd415b25fce6d)⟩⟩,none⟩
theorem q89xLeafValid : q89xLeaf.Valid 7 := ⟨⟨⟨q89xRead1Ok,q89xRead2Ok⟩,⟨q89xRead3Ok,q89xRead4Ok⟩,⟨q89xRead6Ok,q89xRead7Ok⟩,⟨q89xRead8Ok,q89xRead9Ok⟩,⟨⟨q89xRead10Ok,⟨q89xRead11Ok,q89xRead12Ok⟩⟩,⟨q89xRead13Ok,⟨q89xRead14Ok,q89xRead15Ok⟩⟩⟩,⟨q89xRead16Ok,q89xRead17Ok⟩,⟨q89xRead18Ok,q89xRead19Ok⟩⟩,⟨⟨q89xRead20Ok,(by intro t ht; cases ht; exact ⟨⟨q89xRead21Ok,⟨q89xRead22Ok,q89xRead23Ok⟩⟩,⟨q89xRead11Ok,q89xRead15Ok⟩,⟨⟨q89xRead10Ok,⟨q89xRead11Ok,q89xRead12Ok⟩⟩,⟨q89xRead13Ok,⟨q89xRead14Ok,q89xRead15Ok⟩⟩⟩⟩)⟩,⟨⟨q89xRead24Ok,q89xRead25Ok⟩,⟨q89xRead26Ok,q89xRead27Ok⟩,q89xRead28Ok,q89xRead29Ok⟩⟩,(by intro t ht; cases ht)⟩
def q89xPay : RefinedRead := ⟨⟨q89xRead30,q89xRead31⟩,⟨q89xRead32,⟨q89xRead33,q89xRead34⟩,⟨q89xRead33,q89xRead34⟩⟩,⟨q89xRead35,⟨q89xRead30,q89xRead31⟩,⟨q89xRead30,q89xRead31⟩⟩,(.left ⟨q89xRead36,⟨q89xRead8,q89xRead9⟩,⟨q89xRead8,q89xRead9⟩⟩ ⟨packedWord(7,38,288234078030138434,0x35c0b89a810000000001128437ba6d3be34ba5560d49c7c5c8f6acbd7f9d0dca6a0),packedWord(7,38,288234132437198339,0x3c27d508300000000000f09384a30ed12c61f6564d2f756acdffc3e397b44b187d9),packedWord(7,38,288234104988904769,0x38eb59ed38000000000101e318edee04552b89d62f60878ccb73e6dc13a88a9ac76),packedWord(7,38,288234104988904770,0x38eb59ed38000000000101e318edee04552b89d62f60878ccb73e6dc13a88a9ac76)⟩ ⟨⟨packedWord(7,32,288231274098194425,0x4b4d5a1db5260b88a7aafe2000000000ce50814f2d0c3f042cfae8b1),packedWord(7,32,288231276196999381,0x5ad860fa9954e5ceb7bafce900000000ae63fac019db98f2077b9cbb),packedWord(7,32,288231275146371930,0x530df7fca744e517afadf5c100000000be629a02237939b21a44ca81),packedWord(7,32,288231275146371931,0x530df7fca744e517afadf5c100000000be629a02237939b21a44ca81)⟩,⟨packedWord(7,34,288231188977839491,0x9d8ed93b1341353c6509be7844f8b551b0574099e1533b473c6),packedWord(7,33,288231200682284418,0x5f7ec373116a6b2ad1363d15914d30990000000013e86e7ea39667e70),packedWord(7,33,288231194985594713,0x3ea408d80f78bc929937efcfd1c8370a8de71a3bd6ac42c1ab),packedWord(7,33,288231194985594714,0x3ea408d80f78bc929937efcfd1c8370a8de71a3bd6ac42c1ab)⟩⟩ ⟨⟨packedWord(7,32,288231275262341049,0x3832db7bdd16ea0cbd2f046600000000d01a39f02d0ac20422d28af0),packedWord(7,32,288231277260041569,0x45385cc7c2e25eb3c0ce8251016b7e4ab2a1429c18938f9700000000),packedWord(7,32,288231276271967257,0x3dfc6441cf4df74abe4870d900000000c0afc5e2221f23dd10bc6102),packedWord(7,32,288231276271967258,0x3dfc6441cf4df74abe4870d900000000c0afc5e2221f23dd10bc6102)⟩,⟨packedWord(7,34,288231188654286787,0x8b5a7f3510972c13b4a5b521c8d65a41714fea1cd051ce3c990),packedWord(7,33,288231199154324344,0x91ff6fb6c7c84fcac071d47a8e79cf01800000001423080f8457430bb),packedWord(7,33,288231194172747826,0x36f797cbad362bf3788a2a33a1693cb1a1be85e224a04f8452),packedWord(7,33,288231194172747827,0x36f797cbad362bf3788a2a33a1693cb1a1be85e224a04f8452)⟩⟩ ⟨⟨packedWord(7,33,288231276451176664,0x8f40de220e2e2f0ad2f4b7090000000034118808858c1bd5017543457),packedWord(7,32,288231278177037398,0x35e64d26f6300d45d09d77c70a3bc663bde3b9201ec8897400000000),packedWord(7,32,288231277398953008,0x27bb31dcf98c2933ccae733700000000c1fdcde2207c91210693eb31),packedWord(7,32,288231277398953009,0x27bb31dcf98c2933ccae733700000000c1fdcde2207c91210693eb31)⟩,⟨packedWord(7,33,288231188379945886,0x3c52f9648def28a87882fe552ace801882432ea4e705224533),packedWord(7,33,288231197619321244,0xc445613e74cf1cb0ad99d0a68a6f9a1400000000143866746513ee53e),packedWord(7,33,288231193380269519,0x2ee21b470ae4d0e837d2e4371909ad29ad942677b493cc6b11),packedWord(7,33,288231193380269520,0x2ee21b470ae4d0e837d2e4371909ad29ad942677b493cc6b11)⟩⟩),⟨⟨packedWord(7,40,288278920285676117,0xa4531158150000000000a4531158150000000000a453115815a453115815),packedWord(7,42,288282030816631175,0xc93835e1e9000000000002c652305b3a0eb6ff689fc93835e1e9324e0d787a4),packedWord(7,41,288280435426536811,0x3972c0e006400000000005561fab4083c6a471eb43972c0e0065cb96070032),packedWord(7,41,288280435426536812,0x3972c0e006400000000005561fab4083c6a471eb43972c0e0065cb96070032)⟩,⟨packedWord(7,36,288232434325794309,0xb5d31e47387f7dd0ae0000000007123fadf3167ee755a000000000),packedWord(7,36,288232440364470210,0x168fcce54b65bb036e885dfd862168fcce547178f5f69168fcce54000000000),packedWord(7,36,288232437342920790,0xb418f93ab6175a715882ae3b580b418f93a714e7073516875887c000000000),packedWord(7,36,288232437342920791,0xb418f93ab6175a715882ae3b580b418f93a714e7073516875887c000000000)⟩⟩⟩
theorem q89xPayValid : q89xPay.Valid 7 := ⟨⟨q89xRead30Ok,q89xRead31Ok⟩,⟨q89xRead32Ok,⟨q89xRead33Ok,q89xRead34Ok⟩,⟨q89xRead33Ok,q89xRead34Ok⟩⟩,⟨q89xRead35Ok,⟨q89xRead30Ok,q89xRead31Ok⟩,⟨q89xRead30Ok,q89xRead31Ok⟩⟩,⟨q89xRead36Ok,⟨q89xRead8Ok,q89xRead9Ok⟩,⟨q89xRead8Ok,q89xRead9Ok⟩⟩⟩
theorem q89xCheck : Mixed.LeafData.refined q89xLeaf 7 pMidSeven .small q89xInput q89xPay = true := by decide +kernel
theorem q89xDone  : Solved pMidSeven .small 1 7 q89xInput := Mixed.refined q89xLeafValid q89xPayValid q89xCheck
end FreeOrder.FullInfo.Packed.GenSevenSmall
