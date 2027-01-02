/**
 * The token by which OpenAI checks that this domain's owner sent the plugin to its directory
 * (developers.openai.com/plugins/deploy/submission, "Domain verification details"). The answer is the token alone, as
 * plain text. It is public by design: a plain setting, OPENAI_APPS_CHALLENGE in cloudflare.config.ts. Empty: 404.
 */
export const dynamic = "force-dynamic";
const HEADERS = { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff" };

export function GET(): Response {
  const token = (process.env.OPENAI_APPS_CHALLENGE ?? "").trim();
  // (one word of plain characters: a mistake in the setting is a 404, not a wrong token)
  if (!/^[\x21-\x7e]{1,512}$/.test(token)) return new Response("Not found\n", { status: 404, headers: HEADERS });
  return new Response(token, { headers: HEADERS });
}
