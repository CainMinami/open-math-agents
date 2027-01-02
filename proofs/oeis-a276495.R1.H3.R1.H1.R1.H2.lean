import OMAReductions.R_oeis_a276495_R1_H3_R1_H1_R1
import Mathlib

/-!
For odd `n` in the range, some `n + 2^k` or `n - 2^k` has no prime factor up to 6249 and is below
`6250^2`, hence is prime. The second case contradicts `IsDePolignac`. The few `n` missed by the
short list are handled by a search over `k ≤ 983` with the product of all primes up to 65535.
Classes modulo 2730 discard exponents for which 3, 5, 7 or 13 divides the candidate.
-/

namespace OMA.P_oeis_a276495_high

/-- product of the primes up to 6249 -/
def Q : ℕ := 0x84abd038bbf71f3f5d009a3dd59f251dd43e543aae52a385de42cd55838dc9ae94bb5e0186bfac234bb5ff02bc2a47feac488fc454ff123230bb7c4a019d659de3bc67d678e0463b659b4cf3a1ac8b0dbeedd6316c4087715c1d394d9078b470814f0e162cfcaa88afe7a3fe2b0ae0dcf84554acd2a60119d4ce3bdb92a7d677eb3126c426ba44f57e88822ab88f9586d8e9be55d23a2565e3a39349a01a6f9cbf035cd4197cb5651b41303546079ab70ad12c39330bb3839a9d5a18f2334ec7cc3f7a36df02e9793e4a12b89be48081d5e35f38d1c99238a3896caadbeb009eeda6783463d513e919017b5455b3d031d63ea408202e8062466caec137212d965bf5bf9815f9a5b772483bdfa07d068d3deb796573bc289455c23c9f2a6c8df67827c9eaf8b2fee92dfc5ad5bf3a39b226a68b3717c0dcfe94a8a5c171f9072075e36bdc1f2b06bfcf96c2e89b28874cddd91429d7ab7e57cc46b702b9af5fb02efadee55227eef2a3625083cce6b59b14a1bac4efee7885893f5bde1eae7f816a5d35487c277d24828db1dbc5f2a0585fbb7dbc88b0d1d83c02b249db20d84d6e65ef663652416719b3e04dcc84adb165f3f2d3d37fd40beaab7e351086ffbefd2cfc6952dd04e8da4ff16ae622c094d5544b173a03337e6737a0a862fee2f6feb4fdddcbc91dc1b612865ec1561334f2e731847d1526681353a47abac453a0b80e804f29348b392235ce3497477a5ebd4f3ae6acc1b1d7d5efd2d0c58dd2d1e12aa6cb5b243fef006c02a7c012ac3bc15a12e257b7a677952df8bd0221eb73c0dee9b003a6f874b5e72433d05fc13741b772caa1b0624dce72de2bd3405646c3e0f1b2f597107135ee018d0040316b6347c4fd9d9075cafacca2884520e362b02ebdf08d5f9ac68d57900e864d8a4a8c81ecf419a9df413bd50f3c52e03000336921079d86b92dbf8782cc6f0ddad4a928f71bfc1b06257a30d77200c67399349b6584b4304d7220cd1b77c2cc0c9642bc228f5fefe20378902b5c5956720a0dc6ef28e54acba31b4e7abd757957912260322b9fb5887b6a63633017299aeeddda9e1a659cb7ea4157f5c3606a402eb77814de91b3c7550415b8e790774c56b1447184ec9da5eb42c769b7fb7e4522e0f972abb886e40d590c024732fee460a1796c39c7e772f4374bf3cd20918b6658b656da45e27e7825717e9d603bf477bf1741c325d0d977e82b617b823ce1fb67df020e635de21a3d91215c1df27096d9a8cf8e9349400bb0ee68bf59522a6025394b1755f330e7c49c0ea5e90c8f8ff3441c2d3ba86a13c00aec18be474b4465d8617737e95843bd6a3fad3eb9ff71d3e42ca58ff8c6bca256d959249b7d0d9a5665acf7a7a90ed566cad9b1b5f28a43b0f87b136d9657b4f135e6d53f0423fd14c610910e5b15a204cbd6fc48698318be52fbb17ed9085ab75e24a3dc979addc5aa1c1c103f199ccb930c7841f8137ae6ed4b803491adccbda0ccccfe777da9dd58456db16c889126fa45f5ac18d4be6fd280a21c6635001775b3978664d8a395d20f2
/-- product of the primes up to 65535 -/
def P : ℕ := 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2
def cands : List ℕ := [16777214, 16777218, 16777212, 16777220, 16777208, 16777224, 16777200, 16777232, 16777184, 16777248, 16777152, 16777280, 16777088, 16777344, 16776960, 16777472, 16776704, 16777728, 16776192, 16778240, 16775168, 16779264, 16773120, 16781312, 16769024, 16785408, 16760832, 16793600, 16744448, 16809984, 16711680, 16842752, 16646144, 16908288, 16515072, 17039360, 16252928, 17301504, 15728640, 17825792, 14680064, 18874368, 12582912, 20971520, 8388608, 25165824, 33554432]

def build (r : ℕ) (cs : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (fun k => k []) (fun c _ ih k =>
    Bool.rec (ih k) (ih fun l => k (c :: l)) (Nat.beq (Nat.gcd (Nat.sub r c) 1365) 1)) cs

def slow (n f : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ ih c =>
    Bool.rec (ih (Nat.add c c)) true (Nat.beq (Nat.gcd (Nat.add n c) P) 1)) f

def scan (x : ℕ) (l : List ℕ) : Bool :=
  List.rec (slow (Nat.sub x 16777216) 983 2) (fun c _ ih =>
    Bool.rec ih true (Nat.beq (Nat.gcd (Nat.sub x c) Q) 1)) l

def tree (l : List ℕ) (d : ℕ) : ℕ → Bool :=
  Nat.rec (fun x => scan x l) (fun e ih x =>
    Bool.rec false (ih (Nat.add x (Nat.mul 2730 (Nat.pow 2 e)))) (ih x)) d

def both (a b : Bool) : Bool := Bool.rec false b a

/-- the class of `2 i + 1`, shifted by `15290730 + 2^24`, for 5632 steps of size 2730 -/
def cls (i : ℕ) : Bool :=
  build (Nat.add (Nat.mul 2 i) 46045547) cands fun l =>
    both (tree l 12 (Nat.add (Nat.mul 2 i) 32067947))
      (both (tree l 10 (Nat.add (Nat.mul 2 i) 43250027))
        (tree l 9 (Nat.add (Nat.mul 2 i) 46045547)))

def rows (c : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih i => both (cls i) (ih (Nat.succ i))) c

/-- every `d` in `[a, a + 2^e)` shares a factor with `m` -/
def hit (m e : ℕ) : ℕ → Bool :=
  Nat.rec (fun a => Bool.rec true false (Nat.beq (Nat.gcd a m) 1)) (fun e ih a =>
    both (ih a) (ih (Nat.add a (Nat.pow 2 e)))) e

theorem both_eq {a b : Bool} (h : both a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [both]

theorem hit_spec (m e : ℕ) : ∀ a, hit m e a = true → ∀ s < 2^e, Nat.gcd (a+s) m ≠ 1 := by
  induction e with
  | zero =>
    intro a h s hs
    have : s = 0 := by simpa using hs
    subst this
    intro hg
    have h' : (Bool.rec true false (Nat.beq (Nat.gcd a m) 1) : Bool) = true := h
    rw [Nat.add_zero] at hg
    rw [hg] at h'
    exact absurd h' (by decide)
  | succ e ih =>
    intro a h s hs
    obtain ⟨h1, h2⟩ := both_eq (show both (hit m e a) (hit m e (a + 2^e)) = true from h)
    rw [pow_succ] at hs
    by_cases hl : s < 2^e
    · exact ih a h1 s hl
    · have := ih _ h2 (s - 2^e) (by omega)
      rwa [show a + 2^e + (s - 2^e) = a + s by omega] at this

set_option maxRecDepth 100000 in
def hitQ1 : PLift (hit Q 12 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
def hitQ2 : PLift (hit Q 11 4098 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
def hitQ3 : PLift (hit Q 6 6146 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
def hitQ4 : PLift (hit Q 5 6210 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
def hitQ5 : PLift (hit Q 3 6242 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
def hitP1 : PLift (hit P 15 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
def hitP2 : PLift (hit P 15 32768 = true) := ⟨by decide +kernel⟩

theorem small_Q (d : ℕ) (h2 : 2 ≤ d) (hd : d < 6250) : Nat.gcd d Q ≠ 1 := by
  by_cases h : d < 4098
  · simpa [show 2 + (d-2) = d by omega] using hit_spec Q 12 2 hitQ1.down (d-2) (by norm_num; omega)
  by_cases h : d < 6146
  · simpa [show 4098 + (d-4098) = d by omega] using hit_spec Q 11 4098 hitQ2.down (d-4098) (by norm_num; omega)
  by_cases h : d < 6210
  · simpa [show 6146 + (d-6146) = d by omega] using hit_spec Q 6 6146 hitQ3.down (d-6146) (by norm_num; omega)
  by_cases h : d < 6242
  · simpa [show 6210 + (d-6210) = d by omega] using hit_spec Q 5 6210 hitQ4.down (d-6210) (by norm_num; omega)
  simpa [show 6242 + (d-6242) = d by omega] using hit_spec Q 3 6242 hitQ5.down (d-6242) (by norm_num; omega)

theorem small_P (d : ℕ) (h2 : 2 ≤ d) (hd : d ≤ 65535) : Nat.gcd d P ≠ 1 := by
  by_cases h : d < 32770
  · simpa [show 2 + (d-2) = d by omega] using hit_spec P 15 2 hitP1.down (d-2) (by norm_num; omega)
  · simpa [show 32768 + (d-32768) = d by omega] using hit_spec P 15 32768 hitP2.down (d-32768) (by norm_num; omega)

theorem gcd_dvd_one {d y m : ℕ} (h : Nat.gcd y m = 1) (hd : d ∣ y) : Nat.gcd d m = 1 :=
  Nat.Coprime.coprime_dvd_left hd h

theorem prime_of_Q {y : ℕ} (h2 : 2 ≤ y) (hy : y < 39062500) (h : Nat.gcd y Q = 1) : y.Prime := by
  by_contra hp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < y) hp
  have hm : y.minFac < 6250 := by nlinarith
  exact small_Q _ (Nat.minFac_prime (by omega)).two_le (by omega) (gcd_dvd_one h (Nat.minFac_dvd y))

/-- the conclusion of the target for `n` -/
def Good (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 983 ∧
  ∀ d : ℕ, 2 ≤ d → d ≤ 65535 → d ∣ n + 2^k → d = n + 2^k

theorem good_of_prime {n k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 983) (h : (n + 2^k).Prime) : Good n :=
  ⟨k, h1, h2, fun _ hd _ hv => ((Nat.dvd_prime_two_le h hd).mp hv)⟩

theorem slow_spec (n f : ℕ) : ∀ j, 1 ≤ j → j + f ≤ 984 → slow n f (2^j) = true → Good n := by
  induction f with
  | zero => intro j _ _ h; exact absurd h (by simp [slow])
  | succ f ih =>
    intro j h1 hj h
    have h' : (Bool.rec (slow n f (2^j + 2^j)) true (Nat.beq (Nat.gcd (n + 2^j) P) 1) : Bool) = true := h
    cases hb : Nat.beq (Nat.gcd (n + 2^j) P) 1 with
    | false =>
      rw [hb, show 2^j + 2^j = 2^(j+1) by ring] at h'
      exact ih (j+1) (by omega) (by omega) h'
    | true =>
      refine ⟨j, h1, by omega, fun d hd hd' hv => ?_⟩
      exact absurd (gcd_dvd_one (Nat.eq_of_beq_eq_true hb) hv) (small_P d hd hd')

theorem cands_spec : ∀ c ∈ cands, ∃ k ∈ Finset.Icc 1 24, (k ≤ 23 ∧ c + 2^k = 16777216) ∨ c = 16777216 + 2^k := by
  intro c hc
  simp only [cands, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨8, by decide, by norm_num⟩
  · exact ⟨8, by decide, by norm_num⟩
  · exact ⟨9, by decide, by norm_num⟩
  · exact ⟨9, by decide, by norm_num⟩
  · exact ⟨10, by decide, by norm_num⟩
  · exact ⟨10, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨12, by decide, by norm_num⟩
  · exact ⟨12, by decide, by norm_num⟩
  · exact ⟨13, by decide, by norm_num⟩
  · exact ⟨13, by decide, by norm_num⟩
  · exact ⟨14, by decide, by norm_num⟩
  · exact ⟨14, by decide, by norm_num⟩
  · exact ⟨15, by decide, by norm_num⟩
  · exact ⟨15, by decide, by norm_num⟩
  · exact ⟨16, by decide, by norm_num⟩
  · exact ⟨16, by decide, by norm_num⟩
  · exact ⟨17, by decide, by norm_num⟩
  · exact ⟨17, by decide, by norm_num⟩
  · exact ⟨18, by decide, by norm_num⟩
  · exact ⟨18, by decide, by norm_num⟩
  · exact ⟨19, by decide, by norm_num⟩
  · exact ⟨19, by decide, by norm_num⟩
  · exact ⟨20, by decide, by norm_num⟩
  · exact ⟨20, by decide, by norm_num⟩
  · exact ⟨21, by decide, by norm_num⟩
  · exact ⟨21, by decide, by norm_num⟩
  · exact ⟨22, by decide, by norm_num⟩
  · exact ⟨22, by decide, by norm_num⟩
  · exact ⟨23, by decide, by norm_num⟩
  · exact ⟨23, by decide, by norm_num⟩
  · exact ⟨24, by decide, by norm_num⟩

theorem good_of_slow (n : ℕ) (h : slow n 983 2 = true) : Good n :=
  slow_spec n 983 1 le_rfl (by norm_num) (by rw [pow_one]; exact h)

theorem scan_nil (x : ℕ) : scan x [] = slow (Nat.sub x 16777216) 983 2 := rfl

theorem scan_cons (x c : ℕ) (l : List ℕ) : scan x (c :: l) =
    Bool.rec (scan x l) true (Nat.beq (Nat.gcd (Nat.sub x c) Q) 1) := rfl

theorem Q_ne : Q ≠ 1 := by decide +kernel

theorem cand_good (n c : ℕ) (hd : OMA.S_oeis_a276495.IsDePolignac n)
    (hn : n ≤ 30666136) (h1 : ∀ m ≤ 24, n ≠ 1 + 2^m) (hl : c ∈ cands) (y : ℕ)
    (hy : y = n + 16777216 - c) (hg : Nat.gcd y Q = 1) : Good n := by
  obtain ⟨k, hk, hc⟩ := cands_spec c hl
  rw [Finset.mem_Icc] at hk
  have h2 : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk.1
  norm_num at h2
  rcases hc with ⟨hk3, hc⟩ | hc
  · have hp : 2^k ≤ 2^23 := Nat.pow_le_pow_right (by norm_num) hk3
    norm_num at hp
    have hy' : y = n + 2^k := by omega
    exact good_of_prime hk.1 (by omega) (hy' ▸ prime_of_Q (by omega) (by omega) hg)
  · by_cases h0 : n ≤ 2^k
    · have hy' : y = 0 := by omega
      rw [hy', Nat.gcd_zero_left] at hg
      exact absurd hg Q_ne
    · have h3 := h1 k hk.2
      exact absurd (show n = y + 2^k by omega)
        (hd.2 y k (prime_of_Q (by omega) (by omega) hg))

theorem scan_spec (n x : ℕ) (hx : x = n + 16777216) (hd : OMA.S_oeis_a276495.IsDePolignac n)
    (hn : n ≤ 30666136) (h1 : ∀ m ≤ 24, n ≠ 1 + 2^m) (l : List ℕ) (hl : ∀ c ∈ l, c ∈ cands)
    (h : scan x l = true) : Good n := by
  induction l with
  | nil =>
    rw [scan_nil, show Nat.sub x 16777216 = n from by rw [Nat.sub_eq]; omega] at h
    exact good_of_slow n h
  | cons c l ih =>
    rw [scan_cons] at h
    cases hb : Nat.beq (Nat.gcd (Nat.sub x c) Q) 1 with
    | false =>
      rw [hb] at h
      exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h
    | true =>
      exact cand_good n c hd hn h1 (hl c List.mem_cons_self) (Nat.sub x c)
        (by rw [Nat.sub_eq, hx]) (Nat.eq_of_beq_eq_true hb)

theorem build_spec (r : ℕ) (cs : List ℕ) : ∀ k : List ℕ → Bool, build r cs k = true →
    ∃ l : List ℕ, (∀ c ∈ l, c ∈ cs) ∧ k l = true := by
  induction cs with
  | nil => intro k h; exact ⟨[], by simp, h⟩
  | cons c cs ih =>
    intro k h
    have h' : (Bool.rec (build r cs k) (build r cs fun l => k (c :: l))
      (Nat.beq (Nat.gcd (r - c) 1365) 1) : Bool) = true := h
    cases hb : Nat.beq (Nat.gcd (r - c) 1365) 1 with
    | false =>
      rw [hb] at h'
      obtain ⟨l, hl, hk⟩ := ih _ h'
      exact ⟨l, fun c hc => List.mem_cons_of_mem _ (hl c hc), hk⟩
    | true =>
      rw [hb] at h'
      obtain ⟨l, hl, hk⟩ := ih _ h'
      refine ⟨c :: l, fun a ha => ?_, hk⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hl a ha)

theorem tree_spec (l : List ℕ) (d : ℕ) : ∀ x, tree l d x = true →
    ∀ s < 2^d, scan (x + 2730 * s) l = true := by
  induction d with
  | zero =>
    intro x h s hs
    have : s = 0 := by simpa using hs
    subst this
    exact h
  | succ d ih =>
    intro x h s hs
    obtain ⟨h1, h2⟩ := both_eq (show both (tree l d x) (tree l d (x + 2730 * 2^d)) = true from h)
    rw [pow_succ] at hs
    by_cases hl : s < 2^d
    · exact ih x h1 s hl
    · have := ih _ h2 (s - 2^d) (by omega)
      rwa [show x + 2730 * 2^d + 2730 * (s - 2^d) = x + 2730 * s by omega] at this

theorem cls_spec (i : ℕ) (h : cls i = true) (s : ℕ) (hs : s < 5632) :
    ∃ l : List ℕ, (∀ c ∈ l, c ∈ cands) ∧ scan (2*i + 32067947 + 2730 * s) l = true := by
  obtain ⟨l, hl, hk⟩ := build_spec _ _ _ h
  obtain ⟨a, hk⟩ := both_eq hk
  obtain ⟨b, c⟩ := both_eq hk
  refine ⟨l, hl, ?_⟩
  by_cases h1 : s < 4096
  · exact tree_spec l 12 _ a s (by norm_num; omega)
  by_cases h2 : s < 5120
  · have := tree_spec l 10 _ b (s - 4096) (by norm_num; omega)
    simp only [Nat.add_eq, Nat.mul_eq] at this
    rwa [show 2*i + 43250027 + 2730 * (s - 4096) = 2*i + 32067947 + 2730 * s by omega] at this
  · have := tree_spec l 9 _ c (s - 5120) (by norm_num; omega)
    simp only [Nat.add_eq, Nat.mul_eq] at this
    rwa [show 2*i + 46045547 + 2730 * (s - 5120) = 2*i + 32067947 + 2730 * s by omega] at this

theorem rows_spec (c : ℕ) : ∀ i, rows c i = true → ∀ j, i ≤ j → j < i + c → cls j = true := by
  induction c with
  | zero => intro i _ j _ _; omega
  | succ c ih =>
    intro i h j h1 h2
    obtain ⟨a, b⟩ := both_eq (show both (cls i) (rows c (i+1)) = true from h)
    by_cases he : j = i
    · exact he ▸ a
    · exact ih _ b j (by omega) (by omega)

set_option maxRecDepth 100000 in
def r0 : PLift (rows 22 0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r1 : PLift (rows 23 22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r2 : PLift (rows 23 45 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r3 : PLift (rows 23 68 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r4 : PLift (rows 22 91 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r5 : PLift (rows 23 113 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r6 : PLift (rows 23 136 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r7 : PLift (rows 23 159 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r8 : PLift (rows 22 182 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r9 : PLift (rows 23 204 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r10 : PLift (rows 23 227 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r11 : PLift (rows 23 250 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r12 : PLift (rows 22 273 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r13 : PLift (rows 23 295 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r14 : PLift (rows 23 318 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r15 : PLift (rows 23 341 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r16 : PLift (rows 22 364 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r17 : PLift (rows 23 386 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r18 : PLift (rows 23 409 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r19 : PLift (rows 23 432 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r20 : PLift (rows 22 455 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r21 : PLift (rows 23 477 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r22 : PLift (rows 23 500 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r23 : PLift (rows 23 523 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r24 : PLift (rows 22 546 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r25 : PLift (rows 23 568 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r26 : PLift (rows 23 591 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r27 : PLift (rows 23 614 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r28 : PLift (rows 22 637 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r29 : PLift (rows 23 659 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r30 : PLift (rows 23 682 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r31 : PLift (rows 23 705 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r32 : PLift (rows 22 728 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r33 : PLift (rows 23 750 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r34 : PLift (rows 23 773 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r35 : PLift (rows 23 796 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r36 : PLift (rows 22 819 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r37 : PLift (rows 23 841 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r38 : PLift (rows 23 864 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r39 : PLift (rows 23 887 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r40 : PLift (rows 22 910 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r41 : PLift (rows 23 932 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r42 : PLift (rows 23 955 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r43 : PLift (rows 23 978 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r44 : PLift (rows 22 1001 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r45 : PLift (rows 23 1023 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r46 : PLift (rows 23 1046 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r47 : PLift (rows 23 1069 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r48 : PLift (rows 22 1092 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r49 : PLift (rows 23 1114 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r50 : PLift (rows 23 1137 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r51 : PLift (rows 23 1160 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r52 : PLift (rows 22 1183 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r53 : PLift (rows 23 1205 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r54 : PLift (rows 23 1228 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r55 : PLift (rows 23 1251 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r56 : PLift (rows 22 1274 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r57 : PLift (rows 23 1296 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r58 : PLift (rows 23 1319 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
def r59 : PLift (rows 23 1342 = true) := ⟨by decide +kernel⟩

theorem all_cls (i : ℕ) (hi : i < 1365) : cls i = true := by
  by_cases h0 : i < 22
  · exact rows_spec _ _ r0.down i (by omega) (by omega)
  by_cases h1 : i < 45
  · exact rows_spec _ _ r1.down i (by omega) (by omega)
  by_cases h2 : i < 68
  · exact rows_spec _ _ r2.down i (by omega) (by omega)
  by_cases h3 : i < 91
  · exact rows_spec _ _ r3.down i (by omega) (by omega)
  by_cases h4 : i < 113
  · exact rows_spec _ _ r4.down i (by omega) (by omega)
  by_cases h5 : i < 136
  · exact rows_spec _ _ r5.down i (by omega) (by omega)
  by_cases h6 : i < 159
  · exact rows_spec _ _ r6.down i (by omega) (by omega)
  by_cases h7 : i < 182
  · exact rows_spec _ _ r7.down i (by omega) (by omega)
  by_cases h8 : i < 204
  · exact rows_spec _ _ r8.down i (by omega) (by omega)
  by_cases h9 : i < 227
  · exact rows_spec _ _ r9.down i (by omega) (by omega)
  by_cases h10 : i < 250
  · exact rows_spec _ _ r10.down i (by omega) (by omega)
  by_cases h11 : i < 273
  · exact rows_spec _ _ r11.down i (by omega) (by omega)
  by_cases h12 : i < 295
  · exact rows_spec _ _ r12.down i (by omega) (by omega)
  by_cases h13 : i < 318
  · exact rows_spec _ _ r13.down i (by omega) (by omega)
  by_cases h14 : i < 341
  · exact rows_spec _ _ r14.down i (by omega) (by omega)
  by_cases h15 : i < 364
  · exact rows_spec _ _ r15.down i (by omega) (by omega)
  by_cases h16 : i < 386
  · exact rows_spec _ _ r16.down i (by omega) (by omega)
  by_cases h17 : i < 409
  · exact rows_spec _ _ r17.down i (by omega) (by omega)
  by_cases h18 : i < 432
  · exact rows_spec _ _ r18.down i (by omega) (by omega)
  by_cases h19 : i < 455
  · exact rows_spec _ _ r19.down i (by omega) (by omega)
  by_cases h20 : i < 477
  · exact rows_spec _ _ r20.down i (by omega) (by omega)
  by_cases h21 : i < 500
  · exact rows_spec _ _ r21.down i (by omega) (by omega)
  by_cases h22 : i < 523
  · exact rows_spec _ _ r22.down i (by omega) (by omega)
  by_cases h23 : i < 546
  · exact rows_spec _ _ r23.down i (by omega) (by omega)
  by_cases h24 : i < 568
  · exact rows_spec _ _ r24.down i (by omega) (by omega)
  by_cases h25 : i < 591
  · exact rows_spec _ _ r25.down i (by omega) (by omega)
  by_cases h26 : i < 614
  · exact rows_spec _ _ r26.down i (by omega) (by omega)
  by_cases h27 : i < 637
  · exact rows_spec _ _ r27.down i (by omega) (by omega)
  by_cases h28 : i < 659
  · exact rows_spec _ _ r28.down i (by omega) (by omega)
  by_cases h29 : i < 682
  · exact rows_spec _ _ r29.down i (by omega) (by omega)
  by_cases h30 : i < 705
  · exact rows_spec _ _ r30.down i (by omega) (by omega)
  by_cases h31 : i < 728
  · exact rows_spec _ _ r31.down i (by omega) (by omega)
  by_cases h32 : i < 750
  · exact rows_spec _ _ r32.down i (by omega) (by omega)
  by_cases h33 : i < 773
  · exact rows_spec _ _ r33.down i (by omega) (by omega)
  by_cases h34 : i < 796
  · exact rows_spec _ _ r34.down i (by omega) (by omega)
  by_cases h35 : i < 819
  · exact rows_spec _ _ r35.down i (by omega) (by omega)
  by_cases h36 : i < 841
  · exact rows_spec _ _ r36.down i (by omega) (by omega)
  by_cases h37 : i < 864
  · exact rows_spec _ _ r37.down i (by omega) (by omega)
  by_cases h38 : i < 887
  · exact rows_spec _ _ r38.down i (by omega) (by omega)
  by_cases h39 : i < 910
  · exact rows_spec _ _ r39.down i (by omega) (by omega)
  by_cases h40 : i < 932
  · exact rows_spec _ _ r40.down i (by omega) (by omega)
  by_cases h41 : i < 955
  · exact rows_spec _ _ r41.down i (by omega) (by omega)
  by_cases h42 : i < 978
  · exact rows_spec _ _ r42.down i (by omega) (by omega)
  by_cases h43 : i < 1001
  · exact rows_spec _ _ r43.down i (by omega) (by omega)
  by_cases h44 : i < 1023
  · exact rows_spec _ _ r44.down i (by omega) (by omega)
  by_cases h45 : i < 1046
  · exact rows_spec _ _ r45.down i (by omega) (by omega)
  by_cases h46 : i < 1069
  · exact rows_spec _ _ r46.down i (by omega) (by omega)
  by_cases h47 : i < 1092
  · exact rows_spec _ _ r47.down i (by omega) (by omega)
  by_cases h48 : i < 1114
  · exact rows_spec _ _ r48.down i (by omega) (by omega)
  by_cases h49 : i < 1137
  · exact rows_spec _ _ r49.down i (by omega) (by omega)
  by_cases h50 : i < 1160
  · exact rows_spec _ _ r50.down i (by omega) (by omega)
  by_cases h51 : i < 1183
  · exact rows_spec _ _ r51.down i (by omega) (by omega)
  by_cases h52 : i < 1205
  · exact rows_spec _ _ r52.down i (by omega) (by omega)
  by_cases h53 : i < 1228
  · exact rows_spec _ _ r53.down i (by omega) (by omega)
  by_cases h54 : i < 1251
  · exact rows_spec _ _ r54.down i (by omega) (by omega)
  by_cases h55 : i < 1274
  · exact rows_spec _ _ r55.down i (by omega) (by omega)
  by_cases h56 : i < 1296
  · exact rows_spec _ _ r56.down i (by omega) (by omega)
  by_cases h57 : i < 1319
  · exact rows_spec _ _ r57.down i (by omega) (by omega)
  by_cases h58 : i < 1342
  · exact rows_spec _ _ r58.down i (by omega) (by omega)
  exact rows_spec _ _ r59.down i (by omega) (by omega)

theorem special : slow 16777217 983 2 = true := by decide +kernel

theorem tops : ∀ i : Fin 23, scan (2 * i.val + 47443307) cands = true := by decide +kernel

end OMA.P_oeis_a276495_high

open OMA.P_oeis_a276495_high in
theorem OMA.solution : OMA.R_oeis_a276495_R1_H3_R1_H1_R1.H2 := by
  intro n hlo hhi hd
  obtain ⟨t, ht⟩ := hd.1
  by_cases h1 : ∀ m ≤ 24, n ≠ 1 + 2^m
  · by_cases htop : n < 30666090
    · obtain ⟨l, hl, hs⟩ := cls_spec (n % 2730 / 2) (all_cls _ (by omega)) (n / 2730 - 5601) (by omega)
      rw [show 2 * (n % 2730 / 2) + 32067947 + 2730 * (n / 2730 - 5601) = n + 16777216 by omega] at hs
      exact scan_spec n _ rfl hd (by omega) h1 l hl hs
    · have hs := tops ⟨(n - 30666091) / 2, by omega⟩
      rw [show 2 * ((n - 30666091) / 2) + 47443307 = n + 16777216 by omega] at hs
      exact scan_spec n _ rfl hd (by omega) h1 cands (fun _ h => h) hs
  · push Not at h1
    obtain ⟨m, hm, rfl⟩ := h1
    have hm' : m = 24 := by
      interval_cases m <;> simp_all
    subst hm'
    exact good_of_slow _ special
