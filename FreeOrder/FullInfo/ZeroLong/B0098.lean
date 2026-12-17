import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q98xRead1 : Source := ((Grid.page16896.discount.append 512 Grid.page17408.discount).append 1024 Grid.page18432.discount)
private theorem q98xRead1Ok : q98xRead1.Valid 1536 Sample.v := ((Grid.verified16896.1.append Grid.verified17408.1).append Grid.verified18432.1)
private def q98xRead2 : Source := (q98xRead1.block 8 0x4000000030000000000030002400180)
private theorem q98xRead2Ok : q98xRead2.Valid 8 Sample.v := (q98xRead1Ok.block (m:=8) (code:=0x4000000030000000000030002400180) (by decide +kernel))
private def q98xRead3 : Source := (((Grid.page17408.discount.append 512 Grid.page17920.discount).append 1024 (Grid.page18432.discount.append 512 Grid.page16896.discount)).append 2048 Grid.page19968.discount)
private theorem q98xRead3Ok : q98xRead3.Valid 2560 Sample.v := (((Grid.verified17408.1.append Grid.verified17920.1).append (Grid.verified18432.1.append Grid.verified16896.1)).append Grid.verified19968.1)
private def q98xRead4 : Source := (q98xRead3.block 8 0x8000100040007800400028001000040)
private theorem q98xRead4Ok : q98xRead4.Valid 8 Sample.v := (q98xRead3Ok.block (m:=8) (code:=0x8000100040007800400028001000040) (by decide +kernel))
private def q98xRead5 : Source := (Grid.page0.discount.pull 8 0x180c06030180c0603)
private theorem q98xRead5Ok : q98xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x180c06030180c0603)
private def q98xRead6 : Source := (Grid.page0.discount.pull 8 0x20100804020100804)
private theorem q98xRead6Ok : q98xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x20100804020100804)
private def q98xRead7 : Source := (((Grid.page10752.discount.pull 3 0x74b93bf).append 3 (Grid.page10240.discount.slice 150 1)).append 4 ((Grid.page10752.discount.slice 426 1).append 1 (Grid.page10240.discount.pull 3 0x30d2cb1)))
private theorem q98xRead7Ok : q98xRead7.Valid 8 Sample.v :=
  (((Grid.verified10752.1.pullFull 3 0x74b93bf).append (Grid.verified10240.1.slice (i:=150) (m:=1) (by decide +kernel))).append ((Grid.verified10752.1.slice (i:=426) (m:=1) (by decide +kernel)).append (Grid.verified10240.1.pullFull 3 0x30d2cb1)))
private def q98xRead8 : Source := (((Grid.page10752.discount.pull 3 0x74f95c0).append 3 (Grid.page10240.discount.slice 151 1)).append 4 ((Grid.page10752.discount.slice 427 1).append 1 (Grid.page10240.discount.pull 3 0x3112eb2)))
private theorem q98xRead8Ok : q98xRead8.Valid 8 Sample.v :=
  (((Grid.verified10752.1.pullFull 3 0x74f95c0).append (Grid.verified10240.1.slice (i:=151) (m:=1) (by decide +kernel))).append ((Grid.verified10752.1.slice (i:=427) (m:=1) (by decide +kernel)).append (Grid.verified10240.1.pullFull 3 0x3112eb2)))
private def q98xRead9 : Source := ((Grid.page16896.discount.append 512 Grid.page17408.discount).append 1024 (Grid.page16384.discount.append 512 Grid.page17920.discount))
private theorem q98xRead9Ok : q98xRead9.Valid 2048 Sample.v := ((Grid.verified16896.1.append Grid.verified17408.1).append (Grid.verified16384.1.append Grid.verified17920.1))
private def q98xRead10 : Source := (q98xRead9.block 8 0x79f059f029f058f05c302a701cf010f)
private theorem q98xRead10Ok : q98xRead10.Valid 8 Sample.v := (q98xRead9Ok.block (m:=8) (code:=0x79f059f029f058f05c302a701cf010f) (by decide +kernel))
private def q98xRead11 : Source := ((Grid.page17408.discount.append 512 Grid.page17920.discount).append 1024 (Grid.page16896.discount.append 512 Grid.page19456.discount))
private theorem q98xRead11Ok : q98xRead11.Valid 2048 Sample.v := ((Grid.verified17408.1.append Grid.verified17920.1).append (Grid.verified16896.1.append Grid.verified19456.1))
private def q98xRead12 : Source := (q98xRead11.block 8 0x7eb00eb03eb055f03f1025f00df001f)
private theorem q98xRead12Ok : q98xRead12.Valid 8 Sample.v := (q98xRead11Ok.block (m:=8) (code:=0x7eb00eb03eb055f03f1025f00df001f) (by decide +kernel))
private def q98xRead13 : Source := (Grid.aux0.phi.pull 8 0xa0502820070804020)
private theorem q98xRead13Ok : q98xRead13.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0xa0502820070804020 (by decide +kernel))
private def q98xRead14 : Source := (Grid.aux0.dphi.pull 8 0xa0502820070804020)
private theorem q98xRead14Ok : q98xRead14.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0xa0502820070804020 (by decide +kernel))
private def q98xRead15 : Source := (Grid.aux0.dphi.pull 8 0xa8542a21078844221)
private theorem q98xRead15Ok : q98xRead15.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0xa8542a21078844221 (by decide +kernel))
private def q98xRead16 : Source := (Grid.aux0.phi.pull 8 0x30180c0701e160e070)
private theorem q98xRead16Ok : q98xRead16.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x30180c0701e160e070 (by decide +kernel))
private def q98xRead17 : Source := (Grid.aux0.dphi.pull 8 0x30180c0701e160e070)
private theorem q98xRead17Ok : q98xRead17.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x30180c0701e160e070 (by decide +kernel))
private def q98xRead18 : Source := (Grid.aux0.dphi.pull 8 0x30984c2711e964e271)
private theorem q98xRead18Ok : q98xRead18.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x30984c2711e964e271 (by decide +kernel))
private def q98xRead19 : Source := (Grid.aux0.sinc.pull 8 0xa0502820070804020)
private theorem q98xRead19Ok : q98xRead19.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0xa0502820070804020 (by decide +kernel))
private def q98xRead20 : Source := (Grid.aux0.sinc.pull 8 0x30984c2711e964e271)
private theorem q98xRead20Ok : q98xRead20.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x30984c2711e964e271 (by decide +kernel))
private def q98xRead21 : Source := (Grid.aux0.th.pull 8 0xa0502820070804020)
private theorem q98xRead21Ok : q98xRead21.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0xa0502820070804020 (by decide +kernel))
private def q98xRead22 : Source := (Grid.aux0.th.pull 8 0x30984c2711e964e271)
private theorem q98xRead22Ok : q98xRead22.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x30984c2711e964e271 (by decide +kernel))
private def q98xRead23 : Source := ((Grid.page16896.discount.append 512 Grid.page17408.discount).append 1024 (Grid.page17920.discount.append 512 Grid.page18944.discount))
private theorem q98xRead23Ok : q98xRead23.Valid 2048 Sample.v := ((Grid.verified16896.1.append Grid.verified17408.1).append (Grid.verified17920.1.append Grid.verified18944.1))
private def q98xRead24 : Source := (q98xRead23.block 8 0x7000180048000c0030003c002a001e0)
private theorem q98xRead24Ok : q98xRead24.Valid 8 Sample.v := (q98xRead23Ok.block (m:=8) (code:=0x7000180048000c0030003c002a001e0) (by decide +kernel))
private def q98xRead25 : Source := ((Grid.page16896.price.append 512 Grid.page17408.price).append 1024 Grid.page18432.price)
private theorem q98xRead25Ok : q98xRead25.Valid 1536 Sample.U := ((Grid.verified16896.2.append Grid.verified17408.2).append Grid.verified18432.2)
private def q98xRead26 : Source := (q98xRead25.block 8 0x4000000030000000000030002400180)
private theorem q98xRead26Ok : q98xRead26.Valid 8 Sample.U := (q98xRead25Ok.block (m:=8) (code:=0x4000000030000000000030002400180) (by decide +kernel))
private def q98xRead27 : Source := (((Grid.page17408.price.append 512 Grid.page17920.price).append 1024 (Grid.page18432.price.append 512 Grid.page16896.price)).append 2048 Grid.page19968.price)
private theorem q98xRead27Ok : q98xRead27.Valid 2560 Sample.U := (((Grid.verified17408.2.append Grid.verified17920.2).append (Grid.verified18432.2.append Grid.verified16896.2)).append Grid.verified19968.2)
private def q98xRead28 : Source := (q98xRead27.block 8 0x8010101040107810401028101010041)
private theorem q98xRead28Ok : q98xRead28.Valid 8 Sample.U := (q98xRead27Ok.block (m:=8) (code:=0x8010101040107810401028101010041) (by decide +kernel))
private def q98xRead29 : Source := ((Grid.page16896.price.append 512 Grid.page17408.price).append 1024 (Grid.page17920.price.append 512 Grid.page18944.price))
private theorem q98xRead29Ok : q98xRead29.Valid 2048 Sample.U := ((Grid.verified16896.2.append Grid.verified17408.2).append (Grid.verified17920.2.append Grid.verified18944.2))
private def q98xRead30 : Source := (q98xRead29.block 8 0x7000180048000c0030003c002a001e0)
private theorem q98xRead30Ok : q98xRead30.Valid 8 Sample.U := (q98xRead29Ok.block (m:=8) (code:=0x7000180048000c0030003c002a001e0) (by decide +kernel))
private def q98xRead31 : Source := (q98xRead29.block 8 0x7010181048100c1030103c102a101e1)
private theorem q98xRead31Ok : q98xRead31.Valid 8 Sample.U := (q98xRead29Ok.block (m:=8) (code:=0x7010181048100c1030103c102a101e1) (by decide +kernel))
private def q98xRead32 : Source := (Grid.page0.discount.pull 8 0x1d8dc72241c8944a24)
private theorem q98xRead32Ok : q98xRead32.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x1d8dc72241c8944a24)
private def q98xRead33 : Source := (Grid.page0.discount.pull 8 0x40201008040201008)
private theorem q98xRead33Ok : q98xRead33.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x40201008040201008)
private def q98xRead34 : Source := (Grid.page0.discount.pull 8 0xa0502820070804020)
private theorem q98xRead34Ok : q98xRead34.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xa0502820070804020)
private def q98xRead35 : Source := (Grid.page0.discount.pull 8 0x30180c0701e160e070)
private theorem q98xRead35Ok : q98xRead35.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x30180c0701e160e070)
private def q98xRead36 : Source := (Grid.page0.discount.pull 8 0x138984e32108c86432)
private theorem q98xRead36Ok : q98xRead36.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x138984e32108c86432)
private def q98xRead37 : Source := (Grid.page0.discount.pull 8 0x502713c983d2013098)
private theorem q98xRead37Ok : q98xRead37.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x502713c983d2013098)
def q98xInput : Cubes := ⟨⟨⟨packedWord(8,39,288234911637176320,0xc000000000000000000180000000000000000000000000000c0000000012000000001800000000),true⟩,⟨packedWord(8,40,288235014716391424,0xa8000000001800000000480000000000000000004800000000300000000018000000000c00000000),true⟩⟩,⟨⟨packedWord(8,0,288230378350734999,0x0),true⟩,⟨packedWord(8,32,288230380549758255,0x83126e9883126e9883126e980000000083126e98000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,42,288232280902598656,0x2edf0000000bb7c0000002edf000000232740000000000000000232740000008c9d00000023274000000),true⟩,⟨packedWord(8,43,288233086141857792,0x2edf00000005dbe0000000bb7c000000464e800000000000000000bb7c00000023274000000464e8000000),true⟩⟩,⟨⟨packedWord(8,36,288231406943862784,0x800000000000000000800000000000000000800000000000000000000000000000000000),true⟩,⟨packedWord(8,0,288231475663339520,0x0),true⟩⟩⟩
def q98xLeaf : LeafData := ⟨⟨⟨q98xRead2,q98xRead4⟩,⟨⟨packedWord(8,0,288230376957018112,0x0),true⟩,⟨q98xRead5,q98xRead6⟩⟩,⟨⟨packedWord(8,38,288233165196099584,0xb4000000000000000006c000000314000000000000000033c0000000ccc0000003290000000),true⟩,⟨q98xRead7,q98xRead8⟩⟩,⟨packedWord(8,47,288413628089664855,0x53555555940d0000000000014d55555650369aaaaaaca06d3555555940d),packedWord(8,0,288780131965737745,0x0)⟩,⟨q98xRead10,q98xRead12⟩,⟨⟨q98xRead13,⟨q98xRead14,q98xRead15⟩⟩,⟨q98xRead16,⟨q98xRead17,q98xRead18⟩⟩⟩,⟨q98xRead19,q98xRead20⟩,⟨q98xRead21,q98xRead22⟩,⟨⟨packedWord(8,28,288231475728074022,0x807261444f7a0fa9066c64495bda60da52b8190850945ec95),packedWord(8,28,288231475805599965,0x9795c5e3dbd88999cfaba92942e43cf3c0552d3ba7684e97e)⟩,⟨packedWord(8,46,288320549418385498,0x1b0c43d8bb00000000000000ec33c6bfe68ff8d116446000c107e314a95afc53925aa50ef45457a292e0ae29924),packedWord(8,41,288501353224631926,0xe152b130c39548407b3d9ccaa580cc600000000007309bb7093a7dd5b20944a7670a9c982b00909cf8)⟩,⟨packedWord(8,39,288230536456389873,0x37a6925baa6f4d24b754de9a496ea800000000085156c3a68288a1571740000000000000000000),packedWord(8,39,288230655965295303,0x4d6ed9debe9addb3bd7d35bb677af8000000000a540886b5800000000000000000000000000000)⟩,⟨packedWord(8,27,288231474634334345,0x12ed6140f6b1dd4cd224e926ae7279c5cf54af2e6b418be8),true⟩,⟨packedWord(8,40,288231596738209892,0x4aa421db684aa421db684aa421db68bde396aff00000000000883b8ae704bde396aff0bde396aff0),true⟩⟩⟩,⟨⟨q98xRead24,none⟩,⟨⟨q98xRead26,q98xRead28⟩,⟨q98xRead30,q98xRead31⟩,q98xRead32,q98xRead33,⟨packedWord(8,33,288231484122802972,0x6078c57b5cffd2ff5daadad0373ff4bfd4c4fd77d703c62bdbad367803),packedWord(8,33,288231488015026012,0x551e7859d33c8fd4b5479e167aa3cf0b3a6791fa958a6fc1daf2af161f)⟩,⟨packedWord(8,38,288232967341030329,0x824e74fca80000000004420e8060c00000000000000000011083a018333a797a1848b3b8fba3),packedWord(8,38,288232967342251652,0x824e7d41200000000004420ec4abc00000000000000000011083b12af33a79adb348b3b98641)⟩,⟨packedWord(8,38,288233004716053108,0xca7004ec248548101aa5f7f90d8940000000005f7f90d895049a9a40621520406a84362ceab3),packedWord(8,38,288233004717309917,0xca701222408548188375f7f96f2980000000005f7f96f299049aaacd021520620dc4362d2e80)⟩⟩,⟨⟨packedWord(8,39,288230536456389873,0x37a6925baa6f4d24b754de9a496ea800000000085156c3a68288a1571740000000000000000000),packedWord(8,39,288230655965295303,0x4d6ed9debe9addb3bd7d35bb677af8000000000a540886b5800000000000000000000000000000),packedWord(8,39,288230579985228110,0x413a8776b682750eed6d04ea1ddad8000000000950fc68bb61dd29bcd600000000000000000000),packedWord(8,39,288230579985228111,0x413a8776b682750eed6d04ea1ddad8000000000950fc68bb61dd29bcd600000000000000000000)⟩,⟨packedWord(8,34,288231446303149584,0x3c1e4bc5cf0792f173c1e4bc5c00000000c6bd639c16dd25bf700000000000000000),packedWord(8,33,288231467089780821,0x5ec6bb73af635db9d7b1aedce000000008e5f38b50000000000000000000000000),packedWord(8,33,288231458153845279,0x6c111d1536088e8a9b044745400000000f90da330a2ef677640000000000000000),packedWord(8,33,288231458153845280,0x6c111d1536088e8a9b044745400000000f90da330a2ef677640000000000000000)⟩,⟨packedWord(8,35,288231378458638361,0xd452a1c06000000001ca6e97c2000000000000000000e5374be115e801a3b9dc6bb2fa),packedWord(8,36,288231386451658091,0x98eb3037e1b8717b0f4c62956b80000000004c62956b834f1ce3381b8717b0f0e09480bf),packedWord(8,36,288231382532934520,0x8473e39bd0e992ecc9438afd1760000000002a204689337170131623728741f15af888cc),packedWord(8,36,288231382532934521,0x8473e39bd0e992ecc9438afd1760000000002a204689337170131623728741f15af888cc)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,36,288231365932673882,0xed753248ca429dabdacbe4c1ae4000000000fbda0c21b84ab751c830ea07e79213a366eb),packedWord(8,36,288231415554930238,0x9443d14f75cf771ac472c262ce500000000092953db8c24885581113094a12909b7c564e),packedWord(8,36,288231391214290475,0xc571912d88288d3b67a0d289278000000000ca90eefaf542de0fd920644ce0213d2b94e5),packedWord(8,36,288231391214290476,0xc571912d88288d3b67a0d289278000000000ca90eefaf542de0fd920644ce0213d2b94e5)⟩⟩,⟨packedWord(8,38,288232967341030329,0x824e74fca80000000004420e8060c00000000000000000011083a018333a797a1848b3b8fba3),packedWord(8,38,288233004717309917,0xca701222408548188375f7f96f2980000000005f7f96f299049aaacd021520620dc4362d2e80),packedWord(8,38,288232986228340221,0xa906855e9444dfd659f525e9e49800000000003289fab2b90a8faa27d2a593f5a9466c0eb690),packedWord(8,38,288232986228340222,0xa906855e9444dfd659f525e9e49800000000003289fab2b90a8faa27d2a593f5a9466c0eb690)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨⟨packedWord(8,47,288413628089664855,0x53555555940d0000000000014d55555650369aaaaaaca06d3555555940d),packedWord(8,0,288780131965737745,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q98xLeafValid : q98xLeaf.Valid 8 := ⟨⟨⟨q98xRead2Ok,q98xRead4Ok⟩,⟨q98xRead5Ok,q98xRead6Ok⟩,⟨q98xRead7Ok,q98xRead8Ok⟩,⟨q98xRead10Ok,q98xRead12Ok⟩,⟨⟨q98xRead13Ok,⟨q98xRead14Ok,q98xRead15Ok⟩⟩,⟨q98xRead16Ok,⟨q98xRead17Ok,q98xRead18Ok⟩⟩⟩,⟨q98xRead19Ok,q98xRead20Ok⟩,⟨q98xRead21Ok,q98xRead22Ok⟩⟩,⟨⟨q98xRead24Ok,(by intro t ht; cases ht)⟩,⟨⟨q98xRead26Ok,q98xRead28Ok⟩,⟨q98xRead30Ok,q98xRead31Ok⟩,q98xRead32Ok,q98xRead33Ok⟩⟩,(by intro t ht; cases ht)⟩
def q98xPay : BasicRead := ⟨⟨q98xRead34,q98xRead35⟩,⟨q98xRead36,q98xRead37⟩,(.right ⟨packedWord(8,43,288242744219293270,0x8259103a35e1968a7c60e128efe0e12209b3108638f00000000000a386f7222b513e530f2b21a7cd0dd36c),packedWord(8,44,288244953744427205,0xa8e2430194e14d97321abd3afa81149c30000000000044e5af4e80b22b78a8f1510ea09aafadb062fd152b87)⟩ ⟨⟨packedWord(8,38,288232967341030329,0x824e74fca80000000004420e8060c00000000000000000011083a018333a797a1848b3b8fba3),packedWord(8,38,288233004717309917,0xca701222408548188375f7f96f2980000000005f7f96f299049aaacd021520620dc4362d2e80)⟩,⟨packedWord(8,36,288230426284750238,0x22436117c5e9efce985a3c6b6d20000000009ff98e3582b6255a3a083183ccb092dd78d6),packedWord(8,38,288230474326673736,0x60431549d91b354a58c436e1bf924198f21a9ca53b1532c8110b65d1e000000000001f08ba7b)⟩⟩),⟨packedWord(8,45,288271004584401414,0x2fb9341001f17dc9a0800f8bee4d04007c00000000000f95da7b7ca9279658019e0c0000000000000000000000),packedWord(8,45,288271004584401415,0x2fb9341001f17dc9a0800f8bee4d04007c00000000000f95da7b7ca9279658019e0c0000000000000000000000)⟩,⟨packedWord(8,45,288298400523410485,0xe131cea87758000000000019849d535a32000000000000000000000033093aa6b4652aee675c230614a7d450db),packedWord(8,45,288298400523410486,0xe131cea87758000000000019849d535a32000000000000000000000033093aa6b4652aee675c230614a7d450db)⟩⟩
theorem q98xPayValid : q98xPay.Valid 8 := ⟨⟨q98xRead34Ok,q98xRead35Ok⟩,⟨q98xRead36Ok,q98xRead37Ok⟩⟩
theorem q98xCheck : Mixed.Crossing.basic q98xLeaf 8 pMiddleZero .long q98xInput q98xPay = true := by decide +kernel
theorem q98xDone  : Solved pMiddleZero .long 1 8 q98xInput := Mixed.Crossing.basic_sound q98xLeafValid q98xPayValid q98xCheck
end FreeOrder.FullInfo.Packed.GenZeroLong
