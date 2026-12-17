import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q69xRead1 : Source := (Grid.page0.discount.pull 5 0x120c06012090)
private theorem q69xRead1Ok : q69xRead1.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x120c06012090)
private def q69xRead2 : Source := (((Grid.page0.discount.pull 2 0x180c0).append 2 (Grid.page512.discount.pull 2 0x8040)).append 4 (Grid.page0.discount.slice 384 1))
private theorem q69xRead2Ok : q69xRead2.Valid 5 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x180c0).append (Grid.verified512.1.pullFull 2 0x8040)).append (Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q69xRead3 : Source := (Grid.page0.discount.pull 5 0x0)
private theorem q69xRead3Ok : q69xRead3.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x0)
private def q69xRead4 : Source := (Grid.page0.discount.pull 5 0x1008040201)
private theorem q69xRead4Ok : q69xRead4.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x1008040201)
private def q69xRead5 : Source := (Grid.page0.discount.pull 5 0xa27e42c341a)
private theorem q69xRead5Ok : q69xRead5.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0xa27e42c341a)
private def q69xRead6 : Source := (Grid.page0.discount.pull 5 0xa37ec30361b)
private theorem q69xRead6Ok : q69xRead6.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0xa37ec30361b)
private def q69xRead7 : Source := (Grid.page0.discount.pull 5 0xcb9cd049250)
private theorem q69xRead7Ok : q69xRead7.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0xcb9cd049250)
private def q69xRead8 : Source := (((Grid.page0.discount.pull 2 0x11e94).append 2 (Grid.page512.discount.pull 2 0x100f)).append 4 (Grid.page0.discount.slice 324 1))
private theorem q69xRead8Ok : q69xRead8.Valid 5 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x11e94).append (Grid.verified512.1.pullFull 2 0x100f)).append (Grid.verified0.1.slice (i:=324) (m:=1) (by decide +kernel)))
private def q69xRead9 : Source := (Grid.aux0.phi.pull 5 0x3b1b8c0602b)
private theorem q69xRead9Ok : q69xRead9.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0x3b1b8c0602b (by decide +kernel))
private def q69xRead10 : Source := (Grid.aux0.dphi.pull 5 0x3b1b8c0602b)
private theorem q69xRead10Ok : q69xRead10.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x3b1b8c0602b (by decide +kernel))
private def q69xRead11 : Source := (Grid.aux0.dphi.pull 5 0x3c1c0c4622c)
private theorem q69xRead11Ok : q69xRead11.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x3c1c0c4622c (by decide +kernel))
private def q69xRead12 : Source := (Grid.aux0.phi.pull 5 0x54230f88c3f)
private theorem q69xRead12Ok : q69xRead12.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0x54230f88c3f (by decide +kernel))
private def q69xRead13 : Source := (Grid.aux0.dphi.pull 5 0x54230f88c3f)
private theorem q69xRead13Ok : q69xRead13.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x54230f88c3f (by decide +kernel))
private def q69xRead14 : Source := (Grid.aux0.dphi.pull 5 0x55238fc8e40)
private theorem q69xRead14Ok : q69xRead14.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x55238fc8e40 (by decide +kernel))
private def q69xRead15 : Source := (Grid.aux0.sinc.pull 5 0x3b1b8c0602b)
private theorem q69xRead15Ok : q69xRead15.Valid 5 Sample.sinc :=
  (Grid.certified0.sinc.short 5 0x3b1b8c0602b (by decide +kernel))
private def q69xRead16 : Source := (Grid.aux0.sinc.pull 5 0x55238fc8e40)
private theorem q69xRead16Ok : q69xRead16.Valid 5 Sample.sinc :=
  (Grid.certified0.sinc.short 5 0x55238fc8e40 (by decide +kernel))
private def q69xRead17 : Source := (Grid.aux0.th.pull 5 0x3b1b8c0602b)
private theorem q69xRead17Ok : q69xRead17.Valid 5 Sample.th :=
  (Grid.certified0.th.short 5 0x3b1b8c0602b (by decide +kernel))
private def q69xRead18 : Source := (Grid.aux0.th.pull 5 0x55238fc8e40)
private theorem q69xRead18Ok : q69xRead18.Valid 5 Sample.th :=
  (Grid.certified0.th.short 5 0x55238fc8e40 (by decide +kernel))
private def q69xRead19 : Source := (Grid.page0.discount.pull 5 0x150f078150a8)
private theorem q69xRead19Ok : q69xRead19.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x150f078150a8)
private def q69xRead20 : Source := (Grid.aux0.phi.pull 5 0x471f0dc7434)
private theorem q69xRead20Ok : q69xRead20.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0x471f0dc7434 (by decide +kernel))
private def q69xRead21 : Source := (Grid.aux0.dphi.pull 5 0x471f0dc7434)
private theorem q69xRead21Ok : q69xRead21.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x471f0dc7434 (by decide +kernel))
private def q69xRead22 : Source := (Grid.aux0.dphi.pull 5 0x481f8e07635)
private theorem q69xRead22Ok : q69xRead22.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x481f8e07635 (by decide +kernel))
private def q69xRead23 : Source := (Grid.page0.price.pull 5 0x120c06012090)
private theorem q69xRead23Ok : q69xRead23.Valid 5 Sample.U :=
  (Grid.verified0.2.pullFull 5 0x120c06012090)
private def q69xRead24 : Source := (((Grid.page0.price.pull 2 0x182c1).append 2 (Grid.page512.price.pull 2 0x8241)).append 4 (Grid.page0.price.slice 385 1))
private theorem q69xRead24Ok : q69xRead24.Valid 5 Sample.U :=
  (((Grid.verified0.2.pullFull 2 0x182c1).append (Grid.verified512.2.pullFull 2 0x8241)).append (Grid.verified0.2.slice (i:=385) (m:=1) (by decide +kernel)))
private def q69xRead25 : Source := (Grid.page0.price.pull 5 0x150f078150a8)
private theorem q69xRead25Ok : q69xRead25.Valid 5 Sample.U :=
  (Grid.verified0.2.pullFull 5 0x150f078150a8)
private def q69xRead26 : Source := (Grid.page0.price.pull 5 0x151f0f8552a9)
private theorem q69xRead26Ok : q69xRead26.Valid 5 Sample.U :=
  (Grid.verified0.2.pullFull 5 0x151f0f8552a9)
private def q69xRead27 : Source := (Grid.page0.discount.pull 5 0x5020100401)
private theorem q69xRead27Ok : q69xRead27.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x5020100401)
private def q69xRead28 : Source := (Grid.page0.discount.pull 5 0x2010080201)
private theorem q69xRead28Ok : q69xRead28.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x2010080201)
private def q69xRead29 : Source := (Grid.aux0.psi.pull 5 0x471f0dc7434)
private theorem q69xRead29Ok : q69xRead29.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x471f0dc7434 (by decide +kernel))
private def q69xRead30 : Source := (Grid.aux0.psi.pull 5 0x481f8e07635)
private theorem q69xRead30Ok : q69xRead30.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x481f8e07635 (by decide +kernel))
private def q69xRead31 : Source := (Grid.aux0.psi.pull 5 0x3b1b8c0602b)
private theorem q69xRead31Ok : q69xRead31.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x3b1b8c0602b (by decide +kernel))
private def q69xRead32 : Source := (Grid.aux0.psi.pull 5 0x55238fc8e40)
private theorem q69xRead32Ok : q69xRead32.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x55238fc8e40 (by decide +kernel))
private def q69xRead33 : Source := (Grid.page0.discount.pull 5 0x3b1b8c0602b)
private theorem q69xRead33Ok : q69xRead33.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x3b1b8c0602b)
private def q69xRead34 : Source := (Grid.page0.discount.pull 5 0x54230f88c3f)
private theorem q69xRead34Ok : q69xRead34.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x54230f88c3f)
private def q69xRead35 : Source := (Grid.page0.discount.pull 5 0x4a210e87835)
private theorem q69xRead35Ok : q69xRead35.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x4a210e87835)
private def q69xRead36 : Source := (Grid.page0.discount.pull 5 0x3c1c8c4602a)
private theorem q69xRead36Ok : q69xRead36.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x3c1c8c4602a)
private def q69xRead37 : Source := (Grid.page0.discount.pull 5 0x59259089040)
private theorem q69xRead37Ok : q69xRead37.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x59259089040)
private def q69xRead38 : Source := (Grid.page0.discount.pull 5 0x471f0dc7434)
private theorem q69xRead38Ok : q69xRead38.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x471f0dc7434)
def q69xInput : Cubes := ⟨⟨⟨packedWord(5,36,288230414806417408,0x900000000f00000000f00000000000000000000000000),true⟩,⟨packedWord(5,37,288230427691319296,0xc00000000c000000006000000000000000000000000000),true⟩⟩,⟨⟨packedWord(5,33,288230422331200110,0xd4fdf3b68000000000000000000000000),true⟩,⟨packedWord(5,33,288230429478025691,0x1a9fbe76dd4fdf3b680000000353f7cedba9fbe76d),true⟩⟩,⟨⟨packedWord(5,37,288230651029618688,0x18000000004000000002000000001000000000000000000),true⟩,⟨packedWord(5,37,288230685389357056,0x18000000004000000002000000001000000000000000000),true⟩⟩,⟨⟨packedWord(5,36,288230410511450112,0x800000000800000000800000000000000000000000000),true⟩,⟨packedWord(5,37,288230427691319296,0x14000000006000000003000000000000000000000000000),true⟩⟩⟩
def q69xLeaf : LeafData := ⟨⟨⟨q69xRead1,q69xRead2⟩,⟨⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨q69xRead3,q69xRead4⟩⟩,⟨⟨packedWord(5,36,288230383131033600,0x880000000e20000000f10000000000000000000000000),true⟩,⟨q69xRead5,q69xRead6⟩⟩,⟨packedWord(5,42,288250367272216656,0x26fce187990000000000000000000000),packedWord(5,42,288253046494552545,0x330e3386eac0000000000330e3386eaccc38ce1bab330e3386eac)⟩,⟨q69xRead7,q69xRead8⟩,⟨⟨q69xRead9,⟨q69xRead10,q69xRead11⟩⟩,⟨q69xRead12,⟨q69xRead13,q69xRead14⟩⟩⟩,⟨q69xRead15,q69xRead16⟩,⟨q69xRead17,q69xRead18⟩,⟨⟨packedWord(5,44,288235217362478992,0x26a11afc5d900e3a5d4ebc00000000000a5cefb41b9a9d9446272c3),packedWord(5,45,288237935209149938,0x3b23d77e6450158f9bce3f000000000002ae8879551633067279bfbd)⟩,⟨packedWord(5,41,288240461513408161,0x24e5d3a1952211c7013562a9ba2f3c0000000000001fff45fe3),packedWord(5,41,288242430052434025,0x169e53c086100000000006d47726808a4d0ca57a8b28862abcc4)⟩,⟨packedWord(5,40,288233308182719146,0x888888888988888888898888888889e38e38e38e),packedWord(5,41,288233574730992547,0x52bf5a814b295fad40a594afd6a052d1745d1745d)⟩,⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨packedWord(5,36,288230788466680274,0xed9c9b8575314bfd4c53157dd2e53157dd2e000000000),true⟩⟩⟩,⟨⟨q69xRead19,(some ⟨⟨q69xRead20,⟨q69xRead21,q69xRead22⟩⟩,⟨q69xRead10,q69xRead14⟩,⟨⟨q69xRead9,⟨q69xRead10,q69xRead11⟩⟩,⟨q69xRead12,⟨q69xRead13,q69xRead14⟩⟩⟩⟩)⟩,⟨⟨q69xRead23,q69xRead24⟩,⟨q69xRead25,q69xRead26⟩,q69xRead27,q69xRead28,⟨packedWord(5,44,288238757537483745,0x38d3910b76e0000000000000000000000e36e3caf225e36e3caf225),packedWord(5,45,288242662620411634,0x38db8ef8fcc0000000000000000000000238bb91104231c5dc888211)⟩,⟨packedWord(5,32,288231196140963637,0x4011178580d8c87a80d8c87a0000000000000000),packedWord(5,32,288231196141085944,0x401118c680d8cb0080d8cb000000000000000000)⟩,⟨packedWord(5,33,288231196423104352,0x7007ad4491b9055a48dc82ad00000000000000000),packedWord(5,33,288231196423226743,0x7007af7691b90835c8dc841ac0000000000000000)⟩⟩,⟨⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,33,288231453444182314,0x6c7fb962567a88fb5b1fee589460c3599),packedWord(5,32,288231460015062396,0x32c9b836a79a93b3a79a93b3fbbb75c2),packedWord(5,33,288231456827498272,0x418b873d3f7f5540180f6769921277261),packedWord(5,33,288231456827498273,0x418b873d3f7f5540180f6769921277261)⟩,⟨packedWord(5,33,288230538017715865,0x124dac25bf60f46dcfb07a36e40000000000000000),packedWord(5,34,288230539642030121,0x18b4d7d54c8e6fd6a7239bf5a900000000000000000),packedWord(5,34,288230538828197693,0x157c607cba194ec2628653b09800000000000000000),packedWord(5,34,288230538828197694,0x157c607cba194ec2628653b09800000000000000000)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,36,288231190883326087,0x99978e7d499978e7d46f881720fba31a3b88),packedWord(5,36,288231213563539522,0xac10a5a2bac10a5a2b6dbce3930bb7c825de),packedWord(5,36,288231202186533769,0xa32b2d658a32b2d6586e774c922baa766a66),packedWord(5,36,288231202186533770,0xa32b2d658a32b2d6586e774c922baa766a66)⟩⟩,⟨packedWord(5,32,288231196140963637,0x4011178580d8c87a80d8c87a0000000000000000),packedWord(5,33,288231196423226743,0x7007af7691b90835c8dc841ac0000000000000000),packedWord(5,32,288231196272405106,0x567ac8b2caa0f65fcaa0f65f0000000000000000),packedWord(5,32,288231196272405107,0x567ac8b2caa0f65fcaa0f65f0000000000000000)⟩,⟨packedWord(5,40,288233521761801058,0xa7521d94aaa7521d94aa741e28fc53d2659e8534),packedWord(5,40,288233889103808173,0xe5bc8895d6e5bc8895d687fb575469ff384a9fca),packedWord(5,40,288233697219066144,0xc4480d47dcc4480d47dc7d2c5df5a0e6dea67393),packedWord(5,40,288233697219066145,0xc4480d47dcc4480d47dc7d2c5df5a0e6dea67393)⟩,⟨⟨packedWord(5,42,288250367272216656,0x26fce187990000000000000000000000),packedWord(5,42,288253046494552545,0x330e3386eac0000000000330e3386eaccc38ce1bab330e3386eac),packedWord(5,42,288251622753214814,0x14b7d98c08200000000002c69941cbc552df66302094b7d98c082),packedWord(5,42,288251622753214815,0x14b7d98c08200000000002c69941cbc552df66302094b7d98c082)⟩,⟨packedWord(5,0,288231475663339520,0x0),packedWord(5,0,288231475663339520,0x0),packedWord(5,0,288231475663339520,0x0),packedWord(5,0,288231475663339520,0x0)⟩,packedWord(5,40,288233521761801058,0xa7521d94aaa7521d94aa741e28fc53d2659e8534),packedWord(5,40,288233889103808173,0xe5bc8895d6e5bc8895d687fb575469ff384a9fca)⟩⟩,(some ⟨⟨⟨q69xRead29,q69xRead30⟩,⟨q69xRead10,q69xRead14⟩,⟨⟨q69xRead9,⟨q69xRead10,q69xRead11⟩⟩,⟨q69xRead12,⟨q69xRead13,q69xRead14⟩⟩⟩,⟨q69xRead31,q69xRead32⟩,⟨packedWord(5,32,288231464363594435,0x6fee1dcab221a0aa6fee1dcaa7f1909f),packedWord(5,32,288231467745355327,0x19fd658955a3c2e455a3c2e4807cdc54)⟩⟩,⟨packedWord(5,31,288231195940919968,0x2c455cb3a986ece75f522b6c000000000e2ef1e),packedWord(5,33,288231196285954181,0x65d3fe0e8d5c02a3c7ab97a940000000000f33df7),packedWord(5,32,288231196113400777,0x4905403cb77fffc7bb0334d40000000000eb15aa),packedWord(5,32,288231196113400778,0x4905403cb77fffc7bb0334d40000000000eb15aa)⟩⟩)⟩
theorem q69xLeafValid : q69xLeaf.Valid 5 := ⟨⟨⟨q69xRead1Ok,q69xRead2Ok⟩,⟨q69xRead3Ok,q69xRead4Ok⟩,⟨q69xRead5Ok,q69xRead6Ok⟩,⟨q69xRead7Ok,q69xRead8Ok⟩,⟨⟨q69xRead9Ok,⟨q69xRead10Ok,q69xRead11Ok⟩⟩,⟨q69xRead12Ok,⟨q69xRead13Ok,q69xRead14Ok⟩⟩⟩,⟨q69xRead15Ok,q69xRead16Ok⟩,⟨q69xRead17Ok,q69xRead18Ok⟩⟩,⟨⟨q69xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q69xRead20Ok,⟨q69xRead21Ok,q69xRead22Ok⟩⟩,⟨q69xRead10Ok,q69xRead14Ok⟩,⟨⟨q69xRead9Ok,⟨q69xRead10Ok,q69xRead11Ok⟩⟩,⟨q69xRead12Ok,⟨q69xRead13Ok,q69xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q69xRead23Ok,q69xRead24Ok⟩,⟨q69xRead25Ok,q69xRead26Ok⟩,q69xRead27Ok,q69xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q69xRead29Ok,q69xRead30Ok⟩,⟨q69xRead10Ok,q69xRead14Ok⟩,⟨⟨q69xRead9Ok,⟨q69xRead10Ok,q69xRead11Ok⟩⟩,⟨q69xRead12Ok,⟨q69xRead13Ok,q69xRead14Ok⟩⟩⟩,⟨q69xRead31Ok,q69xRead32Ok⟩⟩)⟩
def q69xPay : RefinedRead := ⟨⟨q69xRead33,q69xRead34⟩,⟨q69xRead35,⟨q69xRead36,q69xRead37⟩,⟨q69xRead36,q69xRead37⟩⟩,⟨q69xRead38,⟨q69xRead33,q69xRead34⟩,⟨q69xRead33,q69xRead34⟩⟩,(.right ⟨⟨packedWord(5,35,288231434849601623,0x49bfe36fe000000000000000003651c33316ca386662),packedWord(5,36,288231489296024877,0x38436a4aea3958f1b3a3958f1b3000000000000000000),packedWord(5,33,288231476564016598,0x9bc98695b6a8d1195b54688c80000000000000000),packedWord(5,33,288231476564016599,0x9bc98695b6a8d1195b54688c80000000000000000)⟩,⟨packedWord(5,35,288231315229178524,0xb76b044616ed6088c2612899857a3cccc7e),packedWord(5,35,288231329016050674,0xc5a088b0b8b41116165a39f954fa3a601f6),packedWord(5,35,288231322072381065,0xbe6cb3de97cd967bd25dc5e698fa3d35f2d),packedWord(5,35,288231322072381066,0xbe6cb3de97cd967bd25dc5e698fa3d35f2d)⟩⟩),⟨⟨packedWord(5,45,288284237433854689,0x4d92cea099ec5f9f35d07f5364b3a8267b02943827b65),packedWord(5,45,288307083881080715,0x205ecc59ff6bd91333300e1ec8999980719f94449ea8d),packedWord(5,45,288294010189624446,0x3dbbbc4814fc4442404460182815dd1d1943fbe9d02d5),packedWord(5,45,288294010189624447,0x3dbbbc4814fc4442404460182815dd1d1943fbe9d02d5)⟩,⟨packedWord(5,37,288231515005554923,0x97ce2be5b8001e37ccc000f1be64000000000000000000),packedWord(5,37,288231528430004635,0xce013a0b0d2f2aed3569795769a8000000000000000000),packedWord(5,37,288231521698115038,0xb2ac4bea9a8e1c0635d470e031ac000000000000000000),packedWord(5,37,288231521698115039,0xb2ac4bea9a8e1c0635d470e031ac000000000000000000)⟩⟩⟩
theorem q69xPayValid : q69xPay.Valid 5 := ⟨⟨q69xRead33Ok,q69xRead34Ok⟩,⟨q69xRead35Ok,⟨q69xRead36Ok,q69xRead37Ok⟩,⟨q69xRead36Ok,q69xRead37Ok⟩⟩,⟨q69xRead38Ok,⟨q69xRead33Ok,q69xRead34Ok⟩,⟨q69xRead33Ok,q69xRead34Ok⟩⟩,True.intro⟩
theorem q69xCheck : Mixed.LeafData.refined q69xLeaf 5 pMidFive .small q69xInput q69xPay = true := by decide +kernel
theorem q69xDone  : Solved pMidFive .small 1 5 q69xInput := Mixed.refined q69xLeafValid q69xPayValid q69xCheck
end FreeOrder.FullInfo.Packed.GenFiveSmall
