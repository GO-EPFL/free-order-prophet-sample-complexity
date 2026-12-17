import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q80xRead1 : Source := ((Grid.page2048.discount.append 512 Grid.page3072.discount).append 1024 (Grid.page3584.discount.append 512 Grid.page1536.discount))
private theorem q80xRead1Ok : q80xRead1.Valid 2048 Sample.v := ((Grid.verified2048.1.append Grid.verified3072.1).append (Grid.verified3584.1.append Grid.verified1536.1))
private def q80xRead2 : Source := (q80xRead1.block 9 0x20001000600050002000200020001000100)
private theorem q80xRead2Ok : q80xRead2.Valid 9 Sample.v := (q80xRead1Ok.block (m:=9) (code:=0x20001000600050002000200020001000100) (by decide +kernel))
private def q80xRead3 : Source := ((Grid.page3072.discount.append 512 Grid.page3584.discount).append 1024 (Grid.page4608.discount.append 512 Grid.page2048.discount))
private theorem q80xRead3Ok : q80xRead3.Valid 2048 Sample.v := ((Grid.verified3072.1.append Grid.verified3584.1).append (Grid.verified4608.1.append Grid.verified2048.1))
private def q80xRead4 : Source := (q80xRead3.block 9 0x30000000700040003000300030000000000)
private theorem q80xRead4Ok : q80xRead4.Valid 9 Sample.v := (q80xRead3Ok.block (m:=9) (code:=0x30000000700040003000300030000000000) (by decide +kernel))
private def q80xRead5 : Source := (Grid.page0.discount.pull 9 0x0)
private theorem q80xRead5Ok : q80xRead5.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x0)
private def q80xRead6 : Source := (Grid.page0.discount.pull 9 0x1008040201008040201)
private theorem q80xRead6Ok : q80xRead6.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x1008040201008040201)
private def q80xRead7 : Source := ((Grid.page1536.discount.append 512 Grid.page2048.discount).append 1024 (Grid.page2560.discount.append 512 Grid.page1024.discount))
private theorem q80xRead7Ok : q80xRead7.Valid 2048 Sample.v := ((Grid.verified1536.1.append Grid.verified2048.1).append (Grid.verified2560.1.append Grid.verified1024.1))
private def q80xRead8 : Source := (q80xRead7.block 9 0x2e300bd066104cb02e302e302e300bd00bd)
private theorem q80xRead8Ok : q80xRead8.Valid 9 Sample.v := (q80xRead7Ok.block (m:=9) (code:=0x2e300bd066104cb02e302e302e300bd00bd) (by decide +kernel))
private def q80xRead9 : Source := (q80xRead7.block 9 0x2e400be066204cc02e402e402e400be00be)
private theorem q80xRead9Ok : q80xRead9.Valid 9 Sample.v := (q80xRead7Ok.block (m:=9) (code:=0x2e400be066204cc02e402e402e400be00be) (by decide +kernel))
private def q80xRead10 : Source := ((Grid.page2048.discount.append 512 Grid.page2560.discount).append 1024 (Grid.page3584.discount.append 512 Grid.page1024.discount))
private theorem q80xRead10Ok : q80xRead10.Valid 2048 Sample.v := ((Grid.verified2048.1.append Grid.verified2560.1).append (Grid.verified3584.1.append Grid.verified1024.1))
private def q80xRead11 : Source := (q80xRead10.block 9 0x3e400e407f204f203f203f203c900ae00c9)
private theorem q80xRead11Ok : q80xRead11.Valid 9 Sample.v := (q80xRead10Ok.block (m:=9) (code:=0x3e400e407f204f203f203f203c900ae00c9) (by decide +kernel))
private def q80xRead12 : Source := (((Grid.page2560.discount.append 512 Grid.page3584.discount).append 1024 (Grid.page4608.discount.append 512 Grid.page2048.discount)).append 2048 Grid.page3072.discount)
private theorem q80xRead12Ok : q80xRead12.Valid 2560 Sample.v := (((Grid.verified2560.1.append Grid.verified3584.1).append (Grid.verified4608.1.append Grid.verified2048.1)).append Grid.verified3072.1)
private def q80xRead13 : Source := (q80xRead12.block 9 0x3000800070004000300030002ea01d401df)
private theorem q80xRead13Ok : q80xRead13.Valid 9 Sample.v := (q80xRead12Ok.block (m:=9) (code:=0x3000800070004000300030002ea01d401df) (by decide +kernel))
private def q80xRead14 : Source := (Grid.aux0.phi.pull 9 0x545620)
private theorem q80xRead14Ok : q80xRead14.Valid 9 Sample.phi :=
  (Grid.certified0.phi.short 9 0x545620 (by decide +kernel))
private def q80xRead15 : Source := (Grid.aux0.dphi.pull 9 0x545620)
private theorem q80xRead15Ok : q80xRead15.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x545620 (by decide +kernel))
private def q80xRead16 : Source := (Grid.aux0.dphi.pull 9 0x1008040201008585821)
private theorem q80xRead16Ok : q80xRead16.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x1008040201008585821 (by decide +kernel))
private def q80xRead17 : Source := (Grid.aux0.phi.pull 9 0x1b0d8341a0d068d8a236)
private theorem q80xRead17Ok : q80xRead17.Valid 9 Sample.phi :=
  (Grid.certified0.phi.short 9 0x1b0d8341a0d068d8a236 (by decide +kernel))
private def q80xRead18 : Source := (Grid.aux0.dphi.pull 9 0x1b0d8341a0d068d8a236)
private theorem q80xRead18Ok : q80xRead18.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x1b0d8341a0d068d8a236 (by decide +kernel))
private def q80xRead19 : Source := (Grid.aux0.dphi.pull 9 0x1c0e0381c0e070dca437)
private theorem q80xRead19Ok : q80xRead19.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x1c0e0381c0e070dca437 (by decide +kernel))
private def q80xRead20 : Source := (Grid.aux0.sinc.pull 9 0x545620)
private theorem q80xRead20Ok : q80xRead20.Valid 9 Sample.sinc :=
  (Grid.certified0.sinc.short 9 0x545620 (by decide +kernel))
private def q80xRead21 : Source := (Grid.aux0.sinc.pull 9 0x1c0e0381c0e070dca437)
private theorem q80xRead21Ok : q80xRead21.Valid 9 Sample.sinc :=
  (Grid.certified0.sinc.short 9 0x1c0e0381c0e070dca437 (by decide +kernel))
private def q80xRead22 : Source := (Grid.aux0.th.pull 9 0x545620)
private theorem q80xRead22Ok : q80xRead22.Valid 9 Sample.th :=
  (Grid.certified0.th.short 9 0x545620 (by decide +kernel))
private def q80xRead23 : Source := (Grid.aux0.th.pull 9 0x1c0e0381c0e070dca437)
private theorem q80xRead23Ok : q80xRead23.Valid 9 Sample.th :=
  (Grid.certified0.th.short 9 0x1c0e0381c0e070dca437 (by decide +kernel))
private def q80xRead24 : Source := ((Grid.page2560.discount.append 512 Grid.page3072.discount).append 1024 (Grid.page4096.discount.append 512 Grid.page1536.discount))
private theorem q80xRead24Ok : q80xRead24.Valid 2048 Sample.v := ((Grid.verified2560.1.append Grid.verified3072.1).append (Grid.verified4096.1.append Grid.verified1536.1))
private def q80xRead25 : Source := (q80xRead24.block 9 0x38000800780048003800380038000800080)
private theorem q80xRead25Ok : q80xRead25.Valid 9 Sample.v := (q80xRead24Ok.block (m:=9) (code:=0x38000800780048003800380038000800080) (by decide +kernel))
private def q80xRead26 : Source := ((Grid.page2048.price.append 512 Grid.page3072.price).append 1024 (Grid.page3584.price.append 512 Grid.page1536.price))
private theorem q80xRead26Ok : q80xRead26.Valid 2048 Sample.U := ((Grid.verified2048.2.append Grid.verified3072.2).append (Grid.verified3584.2.append Grid.verified1536.2))
private def q80xRead27 : Source := (q80xRead26.block 9 0x20001000600050002000200020001000100)
private theorem q80xRead27Ok : q80xRead27.Valid 9 Sample.U := (q80xRead26Ok.block (m:=9) (code:=0x20001000600050002000200020001000100) (by decide +kernel))
private def q80xRead28 : Source := ((Grid.page3072.price.append 512 Grid.page3584.price).append 1024 (Grid.page4608.price.append 512 Grid.page2048.price))
private theorem q80xRead28Ok : q80xRead28.Valid 2048 Sample.U := ((Grid.verified3072.2.append Grid.verified3584.2).append (Grid.verified4608.2.append Grid.verified2048.2))
private def q80xRead29 : Source := (q80xRead28.block 9 0x30100010701040103010301030100010001)
private theorem q80xRead29Ok : q80xRead29.Valid 9 Sample.U := (q80xRead28Ok.block (m:=9) (code:=0x30100010701040103010301030100010001) (by decide +kernel))
private def q80xRead30 : Source := ((Grid.page2560.price.append 512 Grid.page3072.price).append 1024 (Grid.page4096.price.append 512 Grid.page1536.price))
private theorem q80xRead30Ok : q80xRead30.Valid 2048 Sample.U := ((Grid.verified2560.2.append Grid.verified3072.2).append (Grid.verified4096.2.append Grid.verified1536.2))
private def q80xRead31 : Source := (q80xRead30.block 9 0x38000800780048003800380038000800080)
private theorem q80xRead31Ok : q80xRead31.Valid 9 Sample.U := (q80xRead30Ok.block (m:=9) (code:=0x38000800780048003800380038000800080) (by decide +kernel))
private def q80xRead32 : Source := (q80xRead30.block 9 0x38100810781048103810381038100810081)
private theorem q80xRead32Ok : q80xRead32.Valid 9 Sample.U := (q80xRead30Ok.block (m:=9) (code:=0x38100810781048103810381038100810081) (by decide +kernel))
private def q80xRead33 : Source := (Grid.page0.discount.pull 9 0x502810040602814100a)
private theorem q80xRead33Ok : q80xRead33.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x502810040602814100a)
def q80xInput : Cubes := ⟨⟨⟨packedWord(9,40,288230788468572160,0x600000000030000000000000000000900000000060000000006000000000600000000030000000003000000000),true⟩,⟨packedWord(9,40,288230994627002368,0x600000000030000000000000000000900000000060000000006000000000600000000030000000003000000000),true⟩⟩,⟨⟨packedWord(9,0,288230469610200104,0x0),true⟩,⟨packedWord(9,0,288230492699944289,0x0),true⟩⟩,⟨⟨packedWord(9,38,288230376151711744,0x10000000008000000001800000000),true⟩,⟨packedWord(9,38,288230410511450112,0x800000000200000000000000000000000000000000000000000000001800000000a000000001800000000),true⟩⟩,⟨⟨packedWord(9,40,288230376151711744,0x80000000004000000000000000000000000000000000000000),true⟩,⟨packedWord(9,40,288230513590665216,0x2000000000200000000060000000002000000000a0000000006000000000000000000000000000002000000000),true⟩⟩⟩
def q80xLeaf : LeafData := ⟨⟨⟨q80xRead2,q80xRead4⟩,⟨⟨packedWord(9,0,288230376151711744,0x0),true⟩,⟨q80xRead5,q80xRead6⟩⟩,⟨⟨packedWord(9,39,288230677067857920,0x48200000004b8000000000000000033500000004820000000904000000120800000012e000000025c0000000),true⟩,⟨q80xRead8,q80xRead9⟩⟩,⟨packedWord(9,0,288240748902917111,0x0),packedWord(9,0,288243311582626889,0x0)⟩,⟨q80xRead11,q80xRead13⟩,⟨⟨q80xRead14,⟨q80xRead15,q80xRead16⟩⟩,⟨q80xRead17,⟨q80xRead18,q80xRead19⟩⟩⟩,⟨q80xRead20,q80xRead21⟩,⟨q80xRead22,q80xRead23⟩,⟨⟨packedWord(9,39,288231605204554297,0x103571aa5a56bb943ea1739c98ffc0000000000103571aa5a206ae354b4432e00491d6b4b37d982ce4d7af83),packedWord(9,40,288231676386147178,0x1c0f7468de4ec6a083e1b95afba01100000000001b6c65aa0d1b6c65aa0d1d5ac151fc53dda847145149824d9c)⟩,⟨packedWord(9,41,288236515437463122,0xcf6056abf934afb49a9c8000000000260e187910ed11f615d3a688fb0ae9d32f82b4b63cc3e4daf32465a9c34a93),packedWord(9,41,288238616419555284,0xf5a67e74963f7843e86c80000000002c61432f724f5a67e74967ad33f3a4b3c9a5048e6cefe84bcbb879b3e09045)⟩,⟨packedWord(9,43,288231475663339520,0x1c00000000022aaaaaaaaaf0000000000),packedWord(9,44,288231475663339520,0xf0000000000700000000009aaaaaaaaab)⟩,⟨packedWord(9,0,288230376151711744,0x0),true⟩,⟨packedWord(9,38,288230513590665216,0xd413cccfe3504f333f800000000000000000000000000000000000001ffffb6bfdb98882f85dffff55933),true⟩⟩⟩,⟨⟨q80xRead25,none⟩,⟨⟨q80xRead27,q80xRead29⟩,⟨q80xRead31,q80xRead32⟩,q80xRead33,q80xRead5,⟨packedWord(9,40,288232004219589418,0x29b731c9c96a1f084e6ad7fbf510c7000000000029b731c9c929b731c9c929b731c9c96a1f084e6a6a1f084e6a),packedWord(9,41,288232183386764924,0x4067d69f0d572261c65ee377920b1d800000000004067d69f0d2033eb4f869019f5a7c355c8987197aae44c38cbd)⟩,⟨packedWord(9,38,288231230797252755,0x142a791c68235ec0716000000000086c49cfff142a791c6850a9e471a142a791c68235ec071608d7b01c58),packedWord(9,38,288231230797385619,0x142a798aed235ec12df800000000086c49ffa7542a798aed50a9e62bb542a798aed235ec12df88d7b04b7e)⟩,⟨packedWord(9,38,288231268775641927,0x18d9773a552d4b242c6c000000000a18728eecd8d9773a556365dce9558d9773a552d4b242c6cb52c90b1b),packedWord(9,38,288231268775786862,0x18d977c9ce2d4b2529e8000000000a1872cb4518d977c9ce6365df27398d977c9ce2d4b2529e8b52c94a7a)⟩⟩,⟨⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,35,288231454236406216,0x34dd3840669ba7080d093180a9e12630153c24c602a78498c054e6909781ac000000001a425e06b),packedWord(9,34,288231464103848072,0x2b0ffd778ac3ff5de2b0ffd778ac3ff5de2b0ffd778ac3ff5de156ade08b000000000aae35948),packedWord(9,34,288231459497784836,0x3008a443dc022910f761e5567fd879559ff61e5567fd879559fd7dff2dcf0000000011e1312cf),packedWord(9,34,288231459497784837,0x3008a443dc022910f761e5567fd879559ff61e5567fd879559fd7dff2dcf0000000011e1312cf)⟩,⟨packedWord(9,37,288230590743504329,0x10cdd19b423fc6d536500000000034ece99d670cdd19b42866e8cda14337466d08ff1b54d947f8daa6ca),packedWord(9,37,288230624983356835,0x127d9a309246a7b7c4b00000000039cf923c8b27d9a309293ecd184949f668c2491a9edf12c8d4f6f896),packedWord(9,37,288230607398833055,0x11a7d6e9a0433b31f1280000000037684d31431a7d6e9a08d3eb74d0469f5ba6810cecc7c4a867663e25),packedWord(9,37,288230607398833056,0x11a7d6e9a0433b31f1280000000037684d31431a7d6e9a08d3eb74d0469f5ba6810cecc7c4a867663e25)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,37,288231369535858860,0x115e5c54137f40e8495cd4edf6092b3ac1cc514fc5b4ef1a7e2da778a9bf3dc1f00000000007b05ee11b),packedWord(9,36,288231414361398467,0xe45e1633de45e1633de45e1633de45e1633de45e1633de45e1633d8282f4acf00000000036abbacd1),packedWord(9,37,288231393218452689,0xfccf237fd78e47b96ac2de0064b238e015b3317c9f08978be4f844ba51810b0f800000000057311ad54),packedWord(9,37,288231393218452690,0xfccf237fd78e47b96ac2de0064b238e015b3317c9f08978be4f844ba51810b0f800000000057311ad54)⟩⟩,⟨packedWord(9,38,288231230797252755,0x142a791c68235ec0716000000000086c49cfff142a791c6850a9e471a142a791c68235ec071608d7b01c58),packedWord(9,38,288231268775786862,0x18d977c9ce2d4b2529e8000000000a1872cb4518d977c9ce6365df27398d977c9ce2d4b2529e8b52c94a7a),packedWord(9,38,288231248358237155,0x1694143bbd28806e0184000000000948455a209694143bbd5a5050eef5694143bbd28806e0184a201b8061),packedWord(9,38,288231248358237156,0x1694143bbd28806e0184000000000948455a209694143bbd5a5050eef5694143bbd28806e0184a201b8061)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q80xLeafValid : q80xLeaf.Valid 9 := ⟨⟨⟨q80xRead2Ok,q80xRead4Ok⟩,⟨q80xRead5Ok,q80xRead6Ok⟩,⟨q80xRead8Ok,q80xRead9Ok⟩,⟨q80xRead11Ok,q80xRead13Ok⟩,⟨⟨q80xRead14Ok,⟨q80xRead15Ok,q80xRead16Ok⟩⟩,⟨q80xRead17Ok,⟨q80xRead18Ok,q80xRead19Ok⟩⟩⟩,⟨q80xRead20Ok,q80xRead21Ok⟩,⟨q80xRead22Ok,q80xRead23Ok⟩⟩,⟨⟨q80xRead25Ok,(by intro t ht; cases ht)⟩,⟨⟨q80xRead27Ok,q80xRead29Ok⟩,⟨q80xRead31Ok,q80xRead32Ok⟩,q80xRead33Ok,q80xRead5Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q80xCheck : Mixed.Tiny.direct q80xLeaf 9 pMidEight .small q80xInput = true := by decide +kernel
theorem q80xDone  : Solved pMidEight .small 1 9 q80xInput := Mixed.Tiny.direct_sound q80xLeafValid q80xCheck
end FreeOrder.FullInfo.Packed.GenEightSmall
